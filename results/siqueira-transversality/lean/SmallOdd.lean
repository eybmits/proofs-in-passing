module

public import Arithmetic
public import SmallOrder
public import ModTwo
public import Global

@[expose] public section

/-! Transversality for every marked complex quadratic closing word whose
branch count is not divisible by four. -/

namespace QuadraticSmall
open NumberField QuadraticCorrespondences.Arithmetic
open Transversality.ModTwo

/-- In a closed finite prefix of a quadratic critical orbit, every
point of the prefix is in the complex closed disk of radius two. -/
theorem closed_prefix_norm_le_two (u : ℕ → ℂ) (hu : ∀ l, ‖u l‖ = 1)
    (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1)) :
    ∀ l ≤ j+1, ‖orbit u a l‖ ≤ 2 := by
  let z := orbit u a
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (j+1))
    (fun l => ‖z l‖) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hmj : m ≤ j := by simpa [Nat.lt_succ_iff] using hm
  have hall (l) (hl : l ≤ j+1) : ‖z l‖ ≤ ‖z m‖ := by
    by_cases h : l ≤ j
    · exact hmax _ (Finset.mem_range.mpr (by omega))
    · have hlast : l = j+1 := by omega
      rw [hlast, show z (j+1) = z (i+1) from hclosed.symm]
      exact hmax _ (Finset.mem_range.mpr (by omega))
  have hrad := norm_sub_le (z (m+1)) a
  have hstep : z (m+1) - a = u m * (z m)^2 := by simp [z,orbit]
  rw [hstep, norm_mul, hu, one_mul, norm_pow] at hrad
  have ha : ‖a‖ ≤ ‖z m‖ := hall 0 (by omega)
  have hnext := hall (m+1) (by omega)
  have hM : ‖z m‖ ≤ 2 := by nlinarith
  exact fun l hl => (hall l hl).trans hM

/-- The finite-ring contradiction joined to the number-field norm
and to the exact equality case on the complex boundary. -/
theorem number_field_negative_impossible {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (u : ℕ → 𝓞 K) (a : 𝓞 K) (k : ℕ)
    (labels : ∀ l, u l ^ (2*(2*k+1)) = 1) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1))
    (hnz : orbit u a i ≠ 0)
    (hseam : orbit u a i + orbit u a j = 0)
    (htan : velocity u a i + velocity u a j = 0) : False := by
  let e (ψ : K →+* ℂ) : (𝓞 K) →+* ℂ := ψ.comp (algebraMap (𝓞 K) K)
  have heinj (ψ : K →+* ℂ) : Function.Injective (e ψ) :=
    ψ.injective.comp Subtype.val_injective
  have labels_unit (ψ : K →+* ℂ) (l) : ‖e ψ (u l)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (by simpa only [map_pow, map_one] using congrArg (e ψ) (labels l))
      (by positivity)
  have hb (ψ : K →+* ℂ) (l) (hl : l ≤ j+1) : ‖e ψ (orbit u a l)‖ ≤ 2 := by
    let U := fun n => e ψ (u n)
    have hc : orbit U (e ψ a) (i+1) = orbit U (e ψ a) (j+1) := by
      simpa only [QuadraticSmall.map_orbit] using congrArg (e ψ) hclosed
    simpa only [QuadraticSmall.map_orbit] using
      closed_prefix_norm_le_two U (labels_unit ψ) _ hij hc l hl
  let _ : Nontrivial (Reduction K) := CharP.nontrivial_of_char_ne_one (v := 2) (by decide)
  cases i with
  | zero =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    apply initial_negative_seam (reduce K) u a l
    · simpa only [add_comm,orbit] using hseam
    · exact (add_comm (velocity u a (l+1)) (velocity u a 0)).trans htan
  | succ i =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨ha, y, hy⟩ := finite_reduced_seam (reduce K) (reduce_eq_zero K) u k labels a i l hseam htan
    have hyne : (y : K) ≠ 0 := by
      intro hz
      have hzero : y = 0 := Subtype.ext hz
      exact hnz (by simp [hy, hzero])
    have hhalf (ψ : K →+* ℂ) : ‖ψ (y : K)‖ ≤ 1 := by
      have bound := hb ψ (i+1) (by omega)
      rw [hy, map_mul, map_ofNat, norm_mul] at bound
      change ‖(2 : ℂ)‖ * ‖ψ (y : K)‖ ≤ 2 at bound
      norm_num at bound
      linarith
    have hone := Transversality.Global.all_embeddings_norm_one hyne y.property hhalf φ
    have hz : ‖e φ (orbit u a (i+1))‖ = 2 := by
      rw [hy, map_mul, map_ofNat, norm_mul]
      change ‖(2 : ℂ)‖ * ‖φ (y : K)‖ = 2
      norm_num [hone]
    have unit : IsUnit (u 0) := (isUnit_pow_iff (by positivity : 2*(2*k+1) ≠ 0)).mp
      (by rw [labels]; exact isUnit_one)
    apply border_excludes_reduced_unit (e φ) (heinj _) (reduce K)
      a (u 0) (u (i+1)) (orbit u a (i+1)) ha (unit.map _)
      (hb φ 0 (by omega)) (labels_unit _ _) (labels_unit _ _) hz
    · simpa only [orbit, map_add, map_mul, map_pow] using hb φ 1 (by omega)
    · simpa only [orbit, map_add, map_mul, map_pow] using hb φ (i+1+1) (by omega)

/-- All marked quadratic correspondences with branch count indivisible
by four. The two incoming coordinates must be nonzero and distinct,
as holds at the first return of a strictly preperiodic orbit. -/
theorem quadratic_branch_count_indivisible_by_four {q : ℕ} (hq : 0 < q)
    (hfour : ¬ 4 ∣ q) (u : ℕ → ℂ) (labels : ∀ l, u l ^ q = 1)
    (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1))
    (hxy : orbit u a i ≠ orbit u a j)
    (hxi : orbit u a i ≠ 0) (hyj : orbit u a j ≠ 0) :
    velocity u a (i+1) ≠ velocity u a (j+1) := by
  intro ht
  obtain ⟨hs,hd⟩ := negative_seam_of_tangency hq u labels a hij hclosed hxy hxi hyj ht
  have ha : IsIntegral ℤ a := integral_orbit hq u labels a hij hclosed 0
  obtain ⟨F, hF, haF, huF⟩ := number_field_labels hq u labels a ha
  let _ : FiniteDimensional ℚ F := hF
  let _ : NumberField F := ⟨⟩
  let φ : F →+* ℂ := F.subtype
  let e : (𝓞 F) →+* ℂ := φ.comp (algebraMap (𝓞 F) F)
  have inj : Function.Injective e := φ.injective.comp Subtype.val_injective
  have hinta : IsIntegral ℤ (⟨a,haF⟩ : F) :=
    (isIntegral_algebraMap_iff (R := ℤ) (B := ℂ)).mp ha
  let b : 𝓞 F := ⟨⟨a,haF⟩,hinta⟩
  have hintu (l) : IsIntegral ℤ (⟨u l,huF l⟩ : F) :=
    (isIntegral_algebraMap_iff (R := ℤ) (B := ℂ)).mp
      (IsIntegral.of_pow hq ((labels l) ▸ isIntegral_one))
  let U (l) : 𝓞 F := ⟨⟨u l,huF l⟩,hintu l⟩
  have eu (l) : e (U l) = u l := rfl
  have eb : e b = a := rfl
  have eo (l) : e (orbit U b l) = orbit u a l := by simp [QuadraticSmall.map_orbit,eu,eb]
  have ev (l) : e (velocity U b l) = velocity u a l := by simp [map_velocity,eu,eb]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q ∣ 2*(2*k+1) := by
    by_cases h : 2 ∣ q
    · exact ⟨q/4, 1, by omega⟩
    · exact ⟨q/2, 2, by omega⟩
  have hl (l) : U l ^ (2*(2*k+1)) = 1 := by
    obtain ⟨r,hr⟩ := hk
    apply inj
    simp only [map_pow, map_one, eu, hr, pow_mul, labels, one_pow]
  apply number_field_negative_impossible φ U b k hl hij
  · exact inj (by simpa only [eo] using hclosed)
  · intro hn
    exact hxi (by simpa only [eo,map_zero] using congrArg e hn)
  · exact inj (by simpa only [map_add, map_zero, eo] using hs)
  · exact inj (by simpa only [map_add, map_zero, ev] using hd)

#print axioms closed_prefix_norm_le_two
#print axioms number_field_negative_impossible
#print axioms quadratic_branch_count_indivisible_by_four
end QuadraticSmall
