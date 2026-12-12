import Quartic28

/-! From the kernel-checked integer coordinate contractions to a pair of
normalized complex codewords satisfying every two-mode loss-pattern KL condition. -/
namespace FiveLoss.Upper28

open ComplexConjugate
set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable def rad : ℝ := Real.sqrt 5217
noncomputable def s : ℂ := rad
noncomputable def w : ℝ := Real.sqrt (3976367230 * rad - 152035001902)
noncomputable def t : ℂ := Complex.I * (w : ℂ)

private theorem rad_sq : rad^2 = 5217 := Real.sq_sqrt (by norm_num)
private theorem rad_pos : 0 < rad := Real.sqrt_pos.2 (by norm_num)
private theorem w_sq : w^2 = 3976367230 * rad - 152035001902 := by
  apply Real.sq_sqrt
  have h : 40 ≤ rad := by nlinarith [rad_sq, rad_pos]
  linarith
private theorem s_sq : s^2 = 5217 := by unfold s; exact_mod_cast rad_sq
private theorem t_sq : t^2 = 152035001902 - 3976367230 * s := by
  have hw : (w : ℂ)^2 = 3976367230 * s - 152035001902 := by unfold s; exact_mod_cast w_sq
  rw [t,mul_pow,Complex.I_sq,hw]; ring
private theorem conj_s : conj s = s := by simp [s]
private theorem conj_t : conj t = -t := by simp [t]

noncomputable def ev (z : Q4) : ℂ := z.a + z.b*s + (z.c + z.d*s)*t

private theorem ev_zero : ev zero = 0 := by simp [ev,zero]
private theorem ev_plus (x y : Q4) : ev (plus x y) = ev x + ev y := by
  simp [ev, plus]; ring
private theorem ev_scale (k : ℕ) (x : Q4) : ev (scale k x) = k * ev x := by
  simp [ev,scale]; ring
private theorem ev_bar (x : Q4) : ev (bar x) = conj (ev x) := by
  simp [ev,bar,conj_s,conj_t]; ring
private theorem ev_times (x y : Q4) : ev (times x y) = ev x * ev y := by
  simp only [ev,times,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  ring_nf
  simp only [s_sq,t_sq]
  ring_nf
  simp only [s_sq]
  ring

private theorem ev_foldr (xs : List Q4) : ev (xs.foldr plus zero) = (xs.map ev).sum := by
  induction xs with
  | nil => simp [ev_zero]
  | cons x xs ih => simp [ev_plus,ih]

/-- Coefficient at output y-occupation j after l losses, k in the y mode. -/
noncomputable def loss (l k : ℕ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  derivCoef l k j * f (j+k)

/-- Inner product on fixed-excitation creation-operator monomials. -/
noncomputable def fockInner (n : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ((List.range (n+1)).map fun j =>
    (((n-j).factorial * j.factorial : ℕ) : ℂ) * conj (f j) * g j).sum

/-- Fock sectors with different numbers of surviving photons are orthogonal. -/
noncomputable def lossGram (l k m h : ℕ) (f g : ℕ → ℂ) : ℂ :=
  if l=m then fockInner (28-l) (loss l k f) (loss m h g) else 0

private theorem rangeEq (l : ℕ) (hl : l ≤ 5) : 29-l = 28-l+1 := by omega

private theorem ev_contraction (l k h : ℕ) (hl : l ≤ 5) (x y : ℕ → Q4) :
    ev (contraction l k h x y) = lossGram l k l h (fun j => ev (x j)) (fun j => ev (y j)) := by
  rw [contraction,ev_foldr]
  simp only [List.map_map,Function.comp_def,ev_scale, ev_times, ev_bar, lossGram, ite_true,
    fockInner,rangeEq l hl,loss, map_mul, map_natCast, weight, Nat.cast_mul]
  congr 1
  apply List.map_congr_left
  intro j hj
  ring

private theorem fockInner_scale (n : ℕ) (c d : ℂ) (x y : ℕ → ℂ) :
    fockInner n (fun j => c*x j) (fun j => d*y j) = conj c * d * fockInner n x y := by
  unfold fockInner
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [map_mul]
  ring

private theorem lossGram_scale (l k m h : ℕ) (c d : ℂ) (x y : ℕ → ℂ) :
    lossGram l k m h (fun j => c*x j) (fun j => d*y j) =
      conj c*d*lossGram l k m h x y := by
  by_cases e : l = m
  · subst m
    simp only [lossGram,ite_true]
    have ex : loss l k (fun j => c*x j) = fun j => c * loss l k x j := by
      funext j; simp only [loss]; ring
    have ey : loss l h (fun j => d*y j) = fun j => d * loss l h y j := by
      funext j; simp only [loss]; ring
    rw [ex,ey,fockInner_scale]
  · simp [lossGram,e]

noncomputable def raw0 : ℕ → ℂ := fun j => ev (u j)
noncomputable def raw1 : ℕ → ℂ := fun j => ev (v j)

private theorem rawKL (l k h : ℕ) (hl : l ≤ 5) (hk : k ≤ l) (hh : h ≤ l) :
    lossGram l k l h raw0 raw1 = 0 ∧ lossGram l k l h raw1 raw0 = 0 ∧
    lossGram l k l h raw1 raw1 = 3 * lossGram l k l h raw0 raw0 := by
  unfold raw0 raw1
  obtain ⟨a,b,c⟩ := exact91 hl hk hh
  exact ⟨by simpa only [ev_contraction _ _ _ hl,ev_zero] using congrArg ev a,
         by simpa only [ev_contraction _ _ _ hl,ev_zero] using congrArg ev b,
         by simpa only [ev_scale,ev_contraction _ _ _ hl, Nat.cast_ofNat] using congrArg ev c⟩

noncomputable def normSq : ℝ := (A0 : ℝ) + (A1 : ℝ)*rad
private theorem normSq_pos : 0 < normSq := by
  have h : (0:ℝ) < A0 := by norm_num [A0]
  have i : (0:ℝ) < A1 := by norm_num [A1]
  exact add_pos h (mul_pos i rad_pos)
private theorem rawNorm : lossGram 0 0 0 0 raw0 raw0 = (normSq : ℂ) := by
  unfold raw0
  have e := congrArg ev exactNorm
  rw [ev_contraction _ _ _ (by decide : 0 ≤ 5)] at e
  simpa [ev, normSq,s] using e

noncomputable def c0 : ℂ := ((Real.sqrt normSq : ℝ) : ℂ)⁻¹
noncomputable def c1 : ℂ := c0 / ((Real.sqrt 3 : ℝ) : ℂ)
noncomputable def code : Bool → ℕ → ℂ
  | false => fun j => c0 * raw0 j
  | true => fun j => c1 * raw1 j

private theorem c0one : conj c0 * c0 * (normSq : ℂ) = 1 := by
  have sq : ((Real.sqrt normSq : ℝ) : ℂ)^2 = (normSq : ℂ) := by
    exact_mod_cast Real.sq_sqrt normSq_pos.le
  have hn : ((Real.sqrt normSq : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr normSq_pos).ne'
  simp only [c0,map_inv₀,Complex.conj_ofReal,← sq]
  field_simp
private theorem ccompare : conj c1 * c1 * 3 = conj c0 * c0 := by
  have sq : ((Real.sqrt 3 : ℝ) : ℂ)^2 = (3:ℂ) := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  simp only [c1,map_div₀,Complex.conj_ofReal]
  field_simp
  linear_combination -(conj c0 * c0)*sq

/-- All two-mode loss patterns of cardinalities at most five have scalar
compression on the two explicit logical words, including mixed cardinalities. -/
theorem lossPatterns (l k m h : ℕ) (hl : l ≤ 5) (_hm : m ≤ 5) (hk : k ≤ l) (hh : h ≤ m) :
    ∃ a : ℂ, ∀ b c : Bool, lossGram l k m h (code b) (code c) = if b=c then a else 0 := by
  by_cases e : l = m
  · subst m
    obtain ⟨uv,vu,vv⟩ := rawKL l k h hl hk hh
    refine ⟨conj c0*c0*lossGram l k l h raw0 raw0, ?_⟩
    intro b c; cases b <;> cases c <;> simp only [code,lossGram_scale,Bool.false_eq_true,
      Bool.true_eq_false,ite_true,ite_false,uv,vu,vv,mul_zero]
    rw [← mul_assoc,ccompare]
  · exact ⟨0,fun b c => by simp [lossGram,e]⟩

/-- At zero losses the two words are exactly orthonormal. -/
theorem code_orthonormal (b c : Bool) :
    lossGram 0 0 0 0 (code b) (code c) = if b=c then 1 else 0 := by
  obtain ⟨uv,vu,vv⟩ := rawKL 0 0 0 (by decide) (by decide) (by decide)
  cases b <;> cases c <;> simp only [code,lossGram_scale,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,uv,vu,vv,mul_zero,rawNorm,c0one]
  rw [← mul_assoc,ccompare,c0one]

#print axioms lossPatterns
#print axioms code_orthonormal
end FiveLoss.Upper28
