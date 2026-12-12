import Upper28

/-! Ordered products of the two single-mode annihilation operators act by the
loss-pattern coefficients verified in `Upper28`. -/
namespace FiveLoss.Upper28

/-- The two lowering operators on homogeneous creation-operator monomials.
`false` differentiates in x, `true` in y. The argument n is the current degree. -/
noncomputable def lower (n : ℕ) (which : Bool) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  if which then (j+1 : ℕ) * f (j+1) else (n-j : ℕ) * f j

/-- Apply the rightmost loss first, keeping track of the new degree. -/
noncomputable def applyWord (f : ℕ → ℂ) : List Bool → ℕ → ℂ
  | [] => f
  | b::w => lower (28-w.length) b (applyWord f w)

def yLosses : List Bool → ℕ
  | [] => 0
  | false::w => yLosses w
  | true::w => yLosses w+1

private theorem y_le (w : List Bool) : yLosses w ≤ w.length := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [yLosses,List.length_cons] <;> omega

private theorem deriv_x (l k j : ℕ) (hk : k ≤ l) :
    derivCoef (l+1) k j = (28-l-j) * derivCoef l k j := by
  unfold derivCoef
  rw [show l+1-k=(l-k)+1 by omega,Nat.descFactorial_succ]
  rw [show 28-(j+k)-(l-k)=28-l-j by omega]
  ring

private theorem deriv_y (l k j : ℕ) :
    derivCoef (l+1) (k+1) j = (j+1) * derivCoef l k (j+1) := by
  unfold derivCoef
  rw [show l+1-(k+1)=l-k by omega,show j+(k+1)=j+1+k by omega,
    Nat.descFactorial_succ,show j+1+k-k=j+1 by omega]
  ring

/-- The coefficient formula covers every order of physical lowering operations. -/
theorem word_action (w : List Bool) (f : ℕ → ℂ) :
    applyWord f w = loss w.length (yLosses w) f := by
  induction w with
  | nil => funext j; simp [applyWord,loss,derivCoef,yLosses]
  | cons b w ih =>
    funext j
    cases b
    · simp [applyWord,lower,loss,ih,yLosses,deriv_x _ _ _ (y_le w),mul_assoc]
    · simp only [applyWord,lower,loss,ih,yLosses,List.length_cons,
        ite_true,deriv_y,Nat.cast_mul]
      rw [show j+(yLosses w+1)=j+1+yLosses w by omega]
      ring

/-- Inner product of the images of two logical words under two specified ordered
products of annihilation operators. Different fixed-degree sectors are orthogonal. -/
noncomputable def wordGram (w v : List Bool) (f g : ℕ → ℂ) : ℂ :=
  if w.length=v.length then fockInner (28-w.length) (applyWord f w) (applyWord g v) else 0

/-- All 63 products of up to five single-mode annihilations, including the
identity, satisfy Knill–Laflamme on the explicit orthonormal complex code. -/
theorem orderedLossKL (w v : List Bool) (hw : w.length ≤ 5) (hv : v.length ≤ 5) :
    ∃ a : ℂ, ∀ b c : Bool, wordGram w v (code b) (code c) = if b=c then a else 0 := by
  simpa only [wordGram,word_action,lossGram] using
    lossPatterns w.length (yLosses w) v.length (yLosses v) hw hv (y_le w) (y_le v)

#print axioms orderedLossKL
end FiveLoss.Upper28
