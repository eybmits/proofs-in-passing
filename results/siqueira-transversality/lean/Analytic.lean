module

public import OrbitIntegral
public import Branch
public import Global

@[expose] public section

/-! # Reduction of analytic tangencies to the quadratic antipodal case -/
namespace Transversality.Analytic
open Filter
open scoped Topology

/-- The arithmetic reduction with the original exponents supplied by the power orbit. -/
theorem field_exception {K : Type*} [Field K] [NumberField K]
    {p q A n : ℕ} (hq : 0 < q) (hpq : q < p) (hn : 0 < n)
    (x V : ℕ → K) (hnz : ∀ i, x i ≠ 0)
    (step : ∀ i, (x (i+1)-x 0)^q = x i^p)
    (v0 : V 0 = 1)
    (vel : ∀ i, V (i+1) = 1+((p:K)/q)*((x (i+1)-x 0)/x i)*V i)
    (closed : x (A+n+1) = x (A+1)) (dist : x A ≠ x (A+n))
    (tangent : V (A+n+1) = V (A+1)) (φ : K →+* ℂ) :
    p = 2*q ∧ x (A+n) = -x A := by
  let g := p.gcd q
  let M := p/g
  let d := q/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have eg : M*g = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have ed : d*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have dpos : 0 < d := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.zero_mul] at ed; omega
  have dg : d < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := g) (b := d) (c := M)
    simpa [ed,eg] using hpq
  have cop : Nat.Coprime d M := (Nat.coprime_div_gcd_div_gcd gp).symm
  have rat : (p:K)/q = (M:K)/d := by
    have q0 : (q:K) ≠ 0 := by exact_mod_cast hq.ne'
    have d0 : (d:K) ≠ 0 := by exact_mod_cast dpos.ne'
    have e : p*d = q*M := by rw [← eg, ← ed]; ring
    field_simp
    exact_mod_cast e
  have close : x (A+1+n) = x (A+1) := by simpa [Nat.add_right_comm] using closed
  have hstep := step (A+n)
  rw [closed] at hstep
  obtain ⟨he,hne⟩ := Branch.seam (hnz A) dist (step A) hstep
  have hb : x (A+1)-x 0 ≠ 0 := by
    intro h
    have e := step A
    rw [h, zero_pow hq.ne'] at e
    exact (pow_ne_zero _ (hnz A)) e.symm
  have vt := Branch.velocity_seam_of_tangent
    (div_ne_zero (show (p:K) ≠ 0 by exact_mod_cast (show p≠0 by omega))
      (show (q:K) ≠ 0 by exact_mod_cast hq.ne'))
    (hnz A) (hnz (A+n)) hb (vel A) (by simpa only [closed] using vel (A+n)) tangent.symm
  have ints (j : ℕ) := OrbitIntegral.isIntegral hq hpq x rfl step
    (show A+1 < A+1+n by omega) close.symm j
  have hi (j : ℕ) := Global.branch_ratio_integral hq hpq.le (hnz j) (ints j) (step j)
  obtain ⟨m2,heta⟩ := Global.tangency_forces_quadratic
    (show 2 ≤ M by omega) dpos.ne' cop (show p ≠ 0 by omega)
    he hne hi v0 (by simpa only [rat] using vel) vt φ
  have d1 : d=1 := by omega
  constructor
  · rw [← eg,← ed,m2,d1,one_mul]
  · have := (div_eq_iff (hnz A)).mp heta
    simpa using this

/-- The derivative of the closing relation can vanish only at the unreduced
quadratic exponent, with antipodal cycle-entry predecessors. -/
theorem tangency_forces_exception {p q A n : ℕ} (hq : 0 < q) (hpq : q < p) (hn : 0 < n)
    (a : ℂ) (u : ℕ → ℂ → ℂ) (h0 : u 0 = id)
    (hdiff : ∀ i, DifferentiableAt ℂ (u i) a)
    (hrel : ∀ i, ∀ᶠ c in 𝓝 a, (u (i+1) c-c)^q = (u i c)^p)
    (hnz : ∀ i, u i a ≠ 0) (hperiod : ∀ j, A+1 ≤ j → u (j+n) a = u j a)
    (hdist : u A a ≠ u (A+n) a)
    (ht : deriv (fun c => u (A+n+1) c-u (A+1) c) a = 0) :
    p = 2*q ∧ u (A+n) a = -u A a := by
  have z0 : u 0 a = a := by simp [h0]
  have step (i : ℕ) := (hrel i).self_of_nhds
  obtain ⟨L,hL,x,hx⟩ := OrbitIntegral.numberFieldModel hq hpq (fun i => u i a) z0 step hn hperiod
  let : NumberField L := hL
  have hxn (i : ℕ) : x i ≠ 0 := by
    intro eq; apply hnz i; rw [← hx i, eq]; rfl
  have xstep (i : ℕ) : (x (i+1)-x 0)^q = x i^p := by
    apply Subtype.ext; change ((x (i+1):ℂ)-(x 0:ℂ))^q = (x i:ℂ)^p
    simpa only [hx,z0] using step i
  let V : ℕ → L := Nat.rec 1 (fun i v => 1+((p:L)/q)*((x (i+1)-x 0)/x i)*v)
  have vr (i : ℕ) : V (i+1) = 1+((p:L)/q)*((x (i+1)-x 0)/x i)*V i := rfl
  have vc (i : ℕ) : (V i).val = deriv (u i) a := by
    induction i with
    | zero => change (1:ℂ) = deriv (u 0) a; simp [h0]
    | succ i ih =>
      rw [vr]
      change 1 + ((p:ℂ)/q) * (((x (i+1)).val - (x 0).val)/(x i).val) * (V i).val = _
      rw [hx,hx,z0,hx,ih]
      exact (Branch.velocity (lt_trans hq hpq) hq (hdiff i).hasDerivAt
        (hdiff (i+1)).hasDerivAt (hrel i) (hnz i)).symm
  have closed : x (A+n+1) = x (A+1) := by
    apply Subtype.ext
    simpa only [hx, Nat.add_right_comm A n 1] using hperiod (A+1) le_rfl
  have xd : x A ≠ x (A+n) := fun h =>
    hdist ((hx A).symm.trans ((congrArg (fun t : L => (t:ℂ)) h).trans (hx _)))
  have eq := (Branch.tangent_iff (hdiff (A+1)).hasDerivAt (hdiff (A+n+1)).hasDerivAt).mp ht
  have vt : V (A+n+1) = V (A+1) := by apply Subtype.ext; simpa only [vc] using eq.symm
  obtain ⟨hq2,he⟩ := field_exception hq hpq hn x V hxn xstep rfl vr closed xd vt L.val.toRingHom
  refine ⟨hq2, ?_⟩
  simpa only [IntermediateField.coe_neg,hx] using congrArg (fun t : L => (t:ℂ)) he


/-- The nonquadratic case holds for formal nondegenerate portraits. -/
theorem nonquadratic_transversality {p q A n : ℕ} (hq : 0 < q) (hpq : q < p) (hn : 0 < n)
    (hne : p ≠ 2*q) (a : ℂ) (u : ℕ → ℂ → ℂ) (h0 : u 0 = id)
    (hdiff : ∀ i, DifferentiableAt ℂ (u i) a)
    (hrel : ∀ i, ∀ᶠ c in 𝓝 a, (u (i+1) c-c)^q = (u i c)^p)
    (hnz : ∀ i, u i a ≠ 0) (hperiod : ∀ j, A+1 ≤ j → u (j+n) a = u j a)
    (hdist : u A a ≠ u (A+n) a) :
    deriv (fun c => u (A+n+1) c-u (A+1) c) a ≠ 0 :=
  fun h => hne (tangency_forces_exception hq hpq hn a u h0 hdiff hrel hnz hperiod hdist h).1

#print axioms nonquadratic_transversality
#print axioms field_exception
#print axioms tangency_forces_exception
end Transversality.Analytic
