import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum


/-!
# Quadratic interference blockade

Finite certificates for the shared matter channel. We work in scaled
ket coordinates, with transpose on real dyad coefficients. The dual
argument starts from a subleading equation. The last two lemmas derive
the factorial bound from a scalar flux inequality. The initial operator
equations and the analytic arguments are in the accompanying note.
-/
namespace Interference

open Matrix

/-- Dual certificate for a subleading covariance equation, valid in any
finite dimension. The right side has two leading-amplitude terms and two
jump terms. The response itself need not be symmetric or unique. -/
theorem dual_zero_entry {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G W T : Matrix ι ι K) (f v b d : ι → K) (μ ν c : K) (i : ι)
    (hs : Wᵀ = W) (hv : W *ᵥ v = 0) (hb : W *ᵥ b = 0) (hd : W *ᵥ d = 0)
    (hdual : Gᵀ * W + W * G = single i i c) (hc : c ≠ 0)
    (h : G * T + T * Gᵀ = vecMulVec f v + vecMulVec v f - μ • vecMulVec b b -
      ν • vecMulVec d d) :
    T i i = 0 := by
  have hfv : trace (W * vecMulVec f v) = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_vecMulVec, hs, trace_mul_comm,
        mul_vecMulVec, hv, zero_vecMulVec, trace_zero]
  have hzero : c * T i i = 0 := by
    calc
      c * T i i = trace (single i i c * T) := (trace_single_mul i i c T).symm
      _ = trace (W * (G * T + T * Gᵀ)) := by
        rw [← hdual, add_mul, mul_add, trace_add, trace_add,
            ← Matrix.mul_assoc W G T, ← Matrix.mul_assoc W T Gᵀ,
            trace_mul_cycle W T Gᵀ, add_comm]
      _ = 0 := by
        rw [h, mul_sub, mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_sub,
            trace_sub, trace_add, hfv, mul_vecMulVec W v f, mul_vecMulVec W b b,
            mul_vecMulVec W d d, hv, hb, hd]
        simp
  exact (mul_eq_zero.mp hzero).resolve_left hc

#print axioms dual_zero_entry

namespace Dipole

/-!
Ordinary photon factors and both losses. The scaled basis is
|n,s⟩ / (√(n!) e_s), e=(1,g,gj). Vacuum is index 0 and |2,0⟩
has index 3. G49 is 49 times the leading-block generator. V9, A9
and R9 are nine times the leading vector and its two jump images.
-/
variable (K : Type*) [Field K]

def G49 : Matrix (Fin 6) (Fin 6) K :=
  !![0, 0, 0, 0, 0, 0;
     49, -49, 49, 0, 0, 0;
     -105, -55, -35, 0, 0, 0;
     0, 98, 0, -98, 98, 0;
     0, -105, 49, -55, -84, 49;
     0, 0, -420, 0, -440, -280]

def witness : Matrix (Fin 6) (Fin 6) K :=
  !![184877, 792330, 369754, 1241660, 1056440, 184877;
     792330, 4383540, 1584660, 8990520, 5515440, 792330;
     369754, 1584660, 739508, 2483320, 2112880, 369754;
     1241660, 8990520, 2483320, 29508080, 10764320, 1241660;
     1056440, 5515440, 2112880, 10764320, 7024640, 1056440;
     184877, 792330, 369754, 1241660, 1056440, 184877]

def V9 : Fin 6 → K := ![9, -7, -16, 0, 7, 13]
def A9 : Fin 6 → K := ![-7, 0, 7, 0, 0, -7]
def R9 : Fin 6 → K := ![-16, 7, 13, 0, -7, 0]

theorem leading [CharZero K] :
    let u : K := -7/9
    let s : K := -16/9
    let w : K := 7/9
    let y : K := 13/9
    let r : K := -7/9
    u-s=1 ∧ 55*u/49+5*s/7= -15/7 ∧ -2*w=2*u ∧
    12*w/7-y= -15*u/7+s ∧ 440*w/49+40*y/7= -60*s/7 ∧
    -2*r=2*w ∧ 47*r/7=y-60*w/7 ∧ u*u=49/81 ∧ r ≠ 0 := by
  norm_num

theorem symmetric : (witness K)ᵀ = witness K := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem kills_leading : witness K *ᵥ V9 K = 0 := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, witness, V9]

theorem kills_photon : witness K *ᵥ A9 K = 0 := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, witness, A9]

theorem kills_matter : witness K *ᵥ R9 K = 0 := by
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, witness, R9]

set_option maxHeartbeats 3200000 in
theorem integer_dual :
    (G49 K)ᵀ * witness K + witness K * G49 K = single 3 3 (-6967658880 : K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, G49, witness, Matrix.single_apply]

/-- Every solution of the actual first subleading block equation in
dyad coordinates has zero |2,0⟩ population at degree six. -/
theorem degree_six [CharZero K] (T : Matrix (Fin 6) (Fin 6) K) (f : Fin 6 → K)
    (h : G49 K * T + T * (G49 K)ᵀ =
      vecMulVec f (V9 K) + vecMulVec (V9 K) f -
      (98/81 : K) • vecMulVec (A9 K) (A9 K) -
      (686/891 : K) • vecMulVec (R9 K) (R9 K)) :
    T 3 3 = 0 :=
  dual_zero_entry (G49 K) (witness K) T f (V9 K) (A9 K) (R9 K)
    (98/81) (686/891) (-6967658880) 3 (symmetric K) (kills_leading K)
    (kills_photon K) (kills_matter K) (integer_dual K) (by norm_num) h

#print axioms leading
#print axioms symmetric
#print axioms kills_leading
#print axioms kills_photon
#print axioms kills_matter
#print axioms integer_dual
#print axioms degree_six
end Dipole

namespace Plane
variable {K : Type*} [Field K]

abbrev Five (K : Type*) := K × K × K × K × K

def step (A B C G J t χ : K) (v : Five K) : Five K :=
  let (p,q,x,y,z) := v
  (A*p-q, G*p+B*q, 2*A*x-2*y-2*p,
   G*x+(A+B)*y-z-(t-B)*p-q, J*y+C*z-χ*q)

def line (t p q : K) : Five K := (p,q,0,-p,-t*p-2*q)

def out (T : Five K → Five K) : ℕ → Five K → K
  | 0, x => x.2.2.1
  | n+1, x => out T n (T x)

theorem graph_invariant (A B C G J t χ p q : K)
    (hJ : J = 2*G+(A-C)*t) (hχ : χ = 2*B-t-2*C) :
    step A B C G J t χ (line t p q) = line t (A*p-q) (G*p+B*q) := by
  subst J
  subst χ
  simp only [step, line, Prod.mk.injEq]
  exact ⟨True.intro, True.intro, by ring, by ring, by ring⟩

theorem graph_sufficient (A B C G J t χ p q : K)
    (hJ : J = 2*G+(A-C)*t) (hχ : χ = 2*B-t-2*C) (n : ℕ) :
    out (step A B C G J t χ) n (line t p q) = 0 := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [out, graph_invariant A B C G J t χ p q hJ hχ]
    exact ih _ _

def photon (K : Type*) [Field K] : Five K :=
  let u : K := -7/9
  let s : K := -16/9
  let w : K := 7/9
  let y : K := 13/9
  let r : K := -7/9
  (-u*u, w-u*s, 0, -u*w, r-u*y)

def matter (K : Type*) [Field K] : Five K :=
  let u : K := -7/9
  let s : K := -16/9
  let w : K := 7/9
  let y : K := 13/9
  let r : K := -7/9
  (w-s*u, y-s*s, 0, r-s*w, -s*y)

/-- Every power of the jump-response matrix vanishes in the
two-photon readout for both physical loss channels. -/
theorem both_outputs (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    let T := step (1 : K) (5/7) (40/7) (55/49) (440/49) (-10/7) (-60/7)
    out T n (photon K) = 0 ∧ out T n (matter K) = 0 := by
  have ha : photon K = line (-10/7) (-49/81) (-49/81) := by
    norm_num [photon, line]
  have hr : matter K = line (-10/7) (-49/81) (-139/81) := by
    norm_num [matter, line]
  dsimp only
  rw [ha, hr]
  constructor <;> apply graph_sufficient <;> norm_num

#print axioms graph_invariant
#print axioms graph_sufficient
#print axioms both_outputs
end Plane

namespace Dipole

/-- At degree eight the fourth excitation sector alone makes a
positive contribution. The last line checks its physical norm with
the scaled ket basis and pair readout. -/
theorem fourth_sector :
    let x : ℚ := -2401/33057
    let y : ℚ := -2401/33057
    let z : ℚ := -3871/33057
    let G : ℚ := 55/49
    let J : ℚ := 440/49
    4*x-4*y=0 ∧ G*x+26*y/7-3*z=0 ∧ J*y+54*z/7= -14/9 ∧
    x*x/2+y*y/G+z*z/(G*J)=230021324701/26444919025800 ∧
    0 < (230021324701/26444919025800 : ℚ) := by
  norm_num

#print axioms fourth_sector

end Dipole

namespace Flux
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- From the squared flux bound, including the case of zero mass.
Here m is the sector number, q its mass, p the preceding mass. -/
theorem step (E m q p : K) (hm : 0 < m) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (h : ((5/7 : K)*m*q)^2 ≤ 16*E^2*m*p*q) :
    m*q ≤ (28*E/5)^2*p := by
  rcases hq.eq_or_lt with hz | hq'
  · rw [← hz, mul_zero]
    exact mul_nonneg (sq_nonneg _) hp
  · apply le_of_mul_le_mul_left _ (mul_pos hm hq')
    calc
      (m*q)*(m*q) = (49/25)*((5/7)*m*q)^2 := by ring
      _ ≤ (49/25)*(16*E^2*m*p*q) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = (m*q)*((28*E/5)^2*p) := by ring

/-- The uniform factorial bound for each sector of an arbitrary
stationary density from the scalar squared flux estimates. -/
theorem factorial_bound (E : K) (p : ℕ → K) (hp : ∀ m, 0 ≤ p m)
    (h : ∀ m : ℕ, ((5/7 : K)*(m+1:ℕ)*p (m+1))^2 ≤
        16*E^2*(m+1:ℕ)*p m*p (m+1)) (n : ℕ) :
    (n.factorial:K)*p n ≤ ((28*E/5)^2)^n*p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := step E (n+1:ℕ) _ _ (by positivity) (hp (n+1)) (hp n) (h n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc
      (↑(n+1:ℕ) * (n.factorial:K))*p (n+1)
          = n.factorial * (↑(n+1:ℕ) * p (n+1)) := by ring
      _ ≤ n.factorial * ((28*E/5)^2*p n) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (28*E/5)^2 * (n.factorial * p n) := by ring
      _ ≤ (28*E/5)^2 * (((28*E/5)^2)^n*p 0) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((28*E/5)^2)^(n+1)*p 0 := by rw [pow_succ]; ring

#print axioms step
#print axioms factorial_bound
end Flux
end Interference
