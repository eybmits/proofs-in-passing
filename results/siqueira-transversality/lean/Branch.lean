module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # The differential of a local branch of the power correspondence -/
noncomputable section
namespace Transversality.Branch

open Filter
open scoped Topology

/-- Differentiate the power relation on a neighborhood of the parameter. -/
theorem velocity {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {a : ℂ} {f g : ℂ → ℂ} {v w : ℂ} (hf : HasDerivAt f v a) (hg : HasDerivAt g w a)
    (hrel : ∀ᶠ c in 𝓝 a, (g c-c)^q = f c^p) (hx : f a ≠ 0) :
    w = 1 + ((p:ℂ)/q) * ((g a-a)/f a) * v := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have lhs := (hg.sub (hasDerivAt_id a)).fun_pow (q+1)
  have rhs := hf.fun_pow (p+1)
  have e := (lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hrel)).unique rhs
  simp only [Pi.sub_apply, id_eq, Nat.add_sub_cancel] at e
  have c := hrel.self_of_nhds
  have eq : ((q+1:ℕ):ℂ) * (w-1) * (f a)^(p+1) * f a =
      ((p+1:ℕ):ℂ) * (f a)^(p+1) * (g a-a) * v := by
    conv_lhs => rw [← c]
    simp only [pow_succ]
    linear_combination (g a-a)*(f a)*e
  have q0 : ((q+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have ee : ((q+1:ℕ):ℂ) * (w-1) * f a = ((p+1:ℕ):ℂ)*(g a-a)*v := by
    apply mul_right_cancel₀ (pow_ne_zero (p+1) hx)
    linear_combination eq
  field_simp [hx,q0]
  linear_combination ee

/-- The two predecessors reaching the same marked point differ by a p-th root of unity. -/
theorem seam {K : Type*} [Field K] {p q : ℕ} {a x y b : K}
    (hx : x ≠ 0) (hxy : x ≠ y) (ex : (b-a)^q = x^p) (ey : (b-a)^q = y^p) :
    (y/x)^p = 1 ∧ y/x ≠ 1 := by
  constructor
  · rw [div_pow, ← ey, ex, div_self (pow_ne_zero _ hx)]
  · intro h
    exact hxy ((div_eq_one_iff_eq hx).mp h).symm

/-- A tangent closing relation forces the seam relation on the two predecessor velocities. -/
theorem velocity_seam_of_tangent {K : Type*} [Field K] {r a x y b vx vy wx wy : K}
    (hr : r ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hb : b-a ≠ 0)
    (rx : wx = 1+r*((b-a)/x)*vx) (ry : wy = 1+r*((b-a)/y)*vy)
    (tangent : wx = wy) : vy = (y/x)*vx := by
  rw [rx,ry] at tangent
  have eq := add_left_cancel tangent
  apply mul_left_cancel₀ (mul_ne_zero hr hb)
  field_simp [hx,hy] at eq ⊢
  linear_combination -eq

/-- Equality of the closing velocities is equivalent to vanishing of the analytic derivative. -/
theorem tangent_iff {a : ℂ} {f g : ℂ → ℂ} {v w : ℂ}
    (hf : HasDerivAt f v a) (hg : HasDerivAt g w a) :
    deriv (fun c => g c-f c) a = 0 ↔ v = w := by
  change deriv (g-f) a = 0 ↔ v = w
  rw [(hg.sub hf).deriv, sub_eq_zero, eq_comm]

#print axioms velocity
#print axioms seam
#print axioms velocity_seam_of_tangent
#print axioms tangent_iff
end Transversality.Branch
