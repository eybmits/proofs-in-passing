module

public import Arithmetic
public import Global
public import OrbitIntegral
public import Expansion
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

/-! Arithmetic transversality for marked quadratic branches. Indices `i,j`
denote the two *incoming* coordinates at a first closing step. -/

namespace QuadraticSmall
open QuadraticCorrespondences.Arithmetic
open IntermediateField

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_orbit (f : R →+* S) (u : ℕ → R) (a : R) (i : ℕ) :
    f (orbit u a i) = orbit (fun k => f (u k)) (f a) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [orbit,ih]

theorem map_velocity (f : R →+* S) (u : ℕ → R) (a : R) (i : ℕ) :
    f (velocity u a i) = velocity (fun k => f (u k)) (f a) i := by
  induction i with
  | zero => exact map_one f
  | succ i ih => simp [velocity,ih,map_orbit,map_ofNat]

/-- Integral factor left after removing the universal 2 in `velocity - 1`. -/
def halfVelocity (u : ℕ → R) (a : R) : ℕ → R
  | 0 => 0
  | j+1 => u j * orbit u a j * velocity u a j

theorem velocity_eq (u : ℕ → R) (a : R) (i : ℕ) :
    velocity u a i = 1 + 2 * halfVelocity u a i := by
  cases i with
  | zero => simp [velocity,halfVelocity]
  | succ j => simp only [velocity,halfVelocity]; ring

end Ring

/-- Negative seam and derivative cancellation are incompatible when all
branch labels have two-power order. The argument includes incoming index zero. -/
theorem negative_impossible {R k : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Field k] [CharP k 2] (red : R →+* k) (u : ℕ → R) (m : ℕ)
    (hlabel : ∀ i, u i ^ 2^m = 1) (a : R) (i j : ℕ)
    (hseam : orbit u a i + orbit u a j = 0)
    (htan : velocity u a i + velocity u a j = 0) : False := by
  have hl (l : ℕ) : red (u l) = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2^m)
    rw [sub_pow_char_pow, ← map_pow, hlabel, map_one, one_pow, sub_self]
  have square (l : ℕ) :
      red (orbit u a l - a) = red (halfVelocity u a l)^2 := by
    cases l with
    | zero => simp [orbit,halfVelocity]
    | succ l => simp [orbit,halfVelocity,hl,reduction_velocity red]
  have hsum : red (halfVelocity u a i) + red (halfVelocity u a j) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [add_sq, ← square, ← square]
    have he := congrArg red hseam
    simp only [map_add,map_zero] at he
    simp only [map_sub]
    linear_combination he + two_eq_zero (k := k) *
      (red (halfVelocity u a i) * red (halfVelocity u a j) - red a)
  have hh : 1 + halfVelocity u a i + halfVelocity u a j = 0 := by
    apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
    rw [mul_zero, velocity_eq, velocity_eq] at *
    linear_combination htan
  have hr := congrArg red hh
  simp only [map_add, map_one, map_zero, add_assoc, hsum, add_zero, one_ne_zero] at hr

/-- One may descend the root of unity itself to a number field without
choosing a number-field model for the entire complex orbit. -/
theorem complex_negative_of_integral_half {η : ℂ} {n : ℕ} (hn : 0 < n)
    (hη : η^n = 1) (hne : η ≠ 1) (hint : IsIntegral ℤ ((η-1)/2)) : η = -1 := by
  let F := ℚ⟮η⟯
  let g : F := AdjoinSimple.gen ℚ η
  have hηint : IsIntegral ℚ η := .of_pow hn (hη ▸ isIntegral_one)
  let : FiniteDimensional ℚ F := adjoin.finiteDimensional hηint
  let : NumberField F := ⟨⟩
  let f : F →+* ℂ := F.subtype
  have hf : f g = η := rfl
  have hpow : g^n = 1 := f.injective (by simpa only [map_pow,map_one,hf] using hη)
  have hgne : g ≠ 1 := fun h => hne (by simpa [h] using hf.symm)
  have hgi : IsIntegral ℤ ((g-1)/2) := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (B := ℂ)).mp
    change IsIntegral ℤ (f ((g-1)/2))
    simpa only [map_div₀,map_sub,map_one,map_ofNat,hf] using hint
  have hneg := (Transversality.Global.exceptional_seam (M := 2) (by decide)
    hn.ne' hpow hgne (by simpa using hgi) f).2
  simpa only [map_neg,map_one,hf] using congrArg f hneg

/-- A maximal ideal over two in the full ring of complex algebraic integers. -/
abbrev O := integralClosure ℤ ℂ

theorem exists_dyadic_ideal :
    ∃ P : Ideal O, P.IsMaximal ∧ (2 : O) ∈ P := by
  let p : Ideal ℤ := Ideal.span {2}
  have htwo : Prime (2:ℤ) := by norm_num
  let : p.IsMaximal := ((Ideal.span_singleton_prime (by norm_num : (2:ℤ) ≠ 0)).2 htwo).isMaximal
    (by simp)
  obtain ⟨P,hP,hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  have h := (P.mem_of_liesOver p 2).mp (Ideal.subset_span (by simp))
  exact ⟨P,hP,by simpa using h⟩

theorem integral_orbit {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hlabel : ∀ l, u l ^ q = 1)
    (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1)) (l : ℕ) :
    IsIntegral ℤ (orbit u a l) := by
  have hstep (n : ℕ) : (orbit u a (n+1)-a)^q = orbit u a n^(2*q) := by
    rw [orbit,add_sub_cancel_left,mul_pow,hlabel,one_mul,pow_mul]
  exact Transversality.OrbitIntegral.isIntegral hq (by omega) _ rfl hstep
    (Nat.succ_lt_succ hij) hclosed l

/-- A finite number-field model simultaneously contains the parameter and
every branch label, even when the chosen infinite word is not periodic. -/
theorem number_field_labels {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (hlabel : ∀ l, u l^q = 1)
    (a : ℂ) (ha : IsIntegral ℤ a) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ a ∈ K ∧ ∀ j, u j ∈ K := by
  classical
  let t := insert a (Polynomial.nthRootsFinset q (1:ℂ))
  have hint (x : ℂ) (hx : x ∈ t) : IsIntegral ℚ x := by
    rcases Finset.mem_insert.mp hx with he | hr
    · exact he ▸ ha.tower_top
    · exact IsIntegral.of_pow hq (((Polynomial.mem_nthRootsFinset hq _).mp hr) ▸ isIntegral_one)
  let K := IntermediateField.adjoin ℚ (↑t : Set ℂ)
  exact ⟨K,IntermediateField.finiteDimensional_adjoin hint,
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert_self _ _),
    fun j => IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert_of_mem
      ((Polynomial.mem_nthRootsFinset hq _).mpr (hlabel j)))⟩

/-- Tangency at a genuine first collision forces opposite incoming
coordinates and opposite incoming parameter velocities. -/
theorem negative_seam_of_tangency {q : ℕ} (hq : 0 < q)
    (u : ℕ → ℂ) (hlabel : ∀ l, u l ^ q = 1) (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1))
    (hxy : orbit u a i ≠ orbit u a j) (hxi : orbit u a i ≠ 0) (hyj : orbit u a j ≠ 0)
    (htan : velocity u a (i+1) = velocity u a (j+1)) :
    orbit u a i + orbit u a j = 0 ∧ velocity u a i + velocity u a j = 0 := by
  let x := orbit u a i
  let y := orbit u a j
  let η := y / x
  have hc : u i*x^2 = u j*y^2 := add_left_cancel hclosed
  have hd : u i*x*velocity u a i = u j*y*velocity u a j := by
    simp only [velocity] at htan
    dsimp [x,y]
    linear_combination (1/2:ℂ) * htan
  have hη : η^(2*q) = 1 := by
    change (y/x)^(2*q) = 1
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hxi)]
    simpa only [mul_pow,hlabel,one_mul,pow_mul] using congrArg (fun t : ℂ => t^q) hc.symm
  have hηx : η*x = y := div_mul_cancel₀ _ hxi
  have hηne : η ≠ 1 := by
    intro he
    exact hxy (by simpa only [he,one_mul] using hηx)
  have hβ : u j ≠ 0 := fun h => by simpa [h,zero_pow hq.ne'] using hlabel j
  have hcross : x*velocity u a j = y*velocity u a i := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u j*y)*(x*velocity u a j-y*velocity u a i) = 0 by
      linear_combination -x*hd + velocity u a i*hc)).resolve_left
    exact mul_ne_zero hβ hyj
  have htan' : velocity u a j = η*velocity u a i := by
    dsimp [η]
    field_simp [show x ≠ 0 from hxi]
    linear_combination hcross
  have huI (l : ℕ) : IsIntegral ℤ (u l) := .of_pow hq (hlabel l ▸ isIntegral_one)
  have hzI := integral_orbit hq u hlabel a hij hclosed
  have hvI (l : ℕ) : IsIntegral ℤ (velocity u a l) := by
    induction l with
    | zero => exact isIntegral_one
    | succ l ih => exact isIntegral_one.add ((((isIntegral_natCast 2).mul (huI l)).mul
        (hzI l)).mul ih)
  have hhI (l : ℕ) : IsIntegral ℤ (halfVelocity u a l) := by
    cases l with
    | zero => exact isIntegral_zero
    | succ l => exact ((huI l).mul (hzI l)).mul (hvI l)
  have eI : IsIntegral ℤ η := .of_pow (show 0 < 2*q by omega) (hη ▸ isIntegral_one)
  have hab : (η-1)/2 = halfVelocity u a j - η*halfVelocity u a i := by
    rw [velocity_eq u a j, velocity_eq u a i] at htan'
    linear_combination (-1/2:ℂ)*htan'
  have he := complex_negative_of_integral_half (by omega : 0 < 2*q) hη hηne
    (hab ▸ (hhI j).sub (eI.mul (hhI i)))
  rw [he,neg_one_mul] at hηx htan'
  exact ⟨by change x+y=0; linear_combination -hηx, by linear_combination htan'⟩

theorem analytic_orbit_eq (u : ℕ → ℂ) (c : ℂ) (i : ℕ) :
    QuadraticExpansion.orbit u i c = orbit u c i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [QuadraticExpansion.orbit,orbit,ih]

theorem analytic_velocity_eq (u : ℕ → ℂ) (c : ℂ) (i : ℕ) :
    QuadraticExpansion.velocity u c i = velocity u c i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [QuadraticExpansion.velocity,velocity,analytic_orbit_eq,ih]

theorem deriv_closing_eq (u : ℕ → ℂ) (a : ℂ) (i j : ℕ) :
    deriv (fun c => orbit u c j - orbit u c i) a = velocity u a j - velocity u a i := by
  have hd (l : ℕ) : HasDerivAt (fun c => orbit u c l) (velocity u a l) a := by
    convert QuadraticExpansion.hasDerivAt_orbit u a l using 1
    · exact funext fun c => (analytic_orbit_eq u c l).symm
    · exact (analytic_velocity_eq u a l).symm
  exact ((hd j).fun_sub (hd i)).deriv

/-- Every first collision of distinct nonzero incoming points in a word of
two-power-order branches is transverse for its parameter, including all
periods and all positive critical-value preperiods. -/
theorem two_power_transversality (m : ℕ) (u : ℕ → ℂ) (hlabel : ∀ l, u l ^ 2^m = 1)
    (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1))
    (hxy : orbit u a i ≠ orbit u a j)
    (hxi : orbit u a i ≠ 0) (hyj : orbit u a j ≠ 0) :
    deriv (fun c => orbit u c (j+1) - orbit u c (i+1)) a ≠ 0 := by
  rw [deriv_closing_eq]
  intro ht
  have ht' := (sub_eq_zero.mp ht).symm
  have hq : 0 < 2 ^ m := by positivity
  obtain ⟨hs,hv⟩ := negative_seam_of_tangency hq u hlabel a hij hclosed hxy hxi hyj ht'
  let a' : O := ⟨a, integral_orbit hq u hlabel a hij hclosed 0⟩
  let u' (l : ℕ) : O := ⟨u l, IsIntegral.of_pow hq (hlabel l ▸ isIntegral_one)⟩
  let f : O →+* ℂ := O.toSubring.subtype
  have hf : Function.Injective f := Subtype.val_injective
  have hfu (l : ℕ) : f (u' l) = u l := rfl
  have hl' (l : ℕ) : u' l ^ 2^m = 1 := hf (by simpa only [map_pow,map_one,hfu] using hlabel l)
  have ho (l : ℕ) : f (orbit u' a' l) = orbit u a l := map_orbit f u' a' l
  have hd (l : ℕ) : f (velocity u' a' l) = velocity u a l := map_velocity f u' a' l
  have hs' : orbit u' a' i + orbit u' a' j = 0 := hf (by simpa only [map_add,map_zero,ho] using hs)
  have hv' : velocity u' a' i + velocity u' a' j = 0 := hf
    (by simpa only [map_add,map_zero,hd] using hv)
  obtain ⟨P,hP,h2mem⟩ := exists_dyadic_ideal
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : CharP (O ⧸ P) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
    (by norm_num only [Nat.cast_ofNat,map_ofNat] at *; exact
      (by simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h2mem))
  exact negative_impossible (Ideal.Quotient.mk P) u' m hl' a' i j hs' hv'

#print axioms negative_impossible
#print axioms complex_negative_of_integral_half
#print axioms exists_dyadic_ideal
#print axioms integral_orbit
#print axioms number_field_labels
#print axioms negative_seam_of_tangency
#print axioms deriv_closing_eq
#print axioms two_power_transversality
end QuadraticSmall
