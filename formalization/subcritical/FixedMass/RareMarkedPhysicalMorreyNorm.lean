import FixedMass.RareMarkedLocalMorreyNorm
import FixedMass.RareScreeningAddedLocal
import FixedMass.ScreeningLastJump

/-! The selected physical covering cells lift to the centered Euclidean
chart. The scaled later addition is the original last screening jump. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem exists_fin_enumeration_with_default {X : Type*} (o : X) (S : Finset X)
    {N : ℕ} (hN : S.card ≤ N) : ∃ f : Fin N → X, ∀ x ∈ S, ∃ i, f i = x := by
  classical
  let e : ↥S ≃ Fin S.card := (Fintype.equivFin ↥S).trans (finCongr (Fintype.card_coe S))
  let f (i : Fin N) := if h : i.val < S.card then (e.symm ⟨i.val,h⟩).1 else o
  refine ⟨f,fun x hx ↦ ?_⟩
  let j := e ⟨x,hx⟩
  refine ⟨Fin.castLE hN j,?_⟩
  have hj : (Fin.castLE hN j).val < S.card := j.isLt
  rw [show f (Fin.castLE hN j) = (e.symm ⟨(Fin.castLE hN j).val,hj⟩).1 from dif_pos hj]
  change (e.symm j).1 = x
  rw [show e.symm j = ⟨x,hx⟩ from e.symm_apply_apply _]

set_option maxHeartbeats 1300000 in
theorem exists_rarePhysicalChart_cellCover_of_torus
    {ρ M s t : ℝ} (hρ : 0 < ρ) (hs : s ≤ t) (hInside : ρ*(M+t) < 1/2)
    (F : UnitTorus → ℝ) (S : Finset UnitTorus) {N : ℕ} (hN : S.card ≤ N)
    (hCover : ∀ x ∈ closedBall (0:UnitTorus) (ρ*M), F x ≠ 0 →
      ∃ y ∈ S, x ∈ closedBall y (ρ*s)) :
    ∃ c : Fin N → Coordinates 4, ∀ x ∈ closedBall 0 M, ρ^2*F (torusProjection4 1 (ρ • x)) ≠ 0 →
      ∃ j, x ∈ closedBall (c j) t := by
  obtain ⟨g,hg⟩ := exists_fin_enumeration_with_default (0:UnitTorus) S hN
  refine ⟨fun i ↦ rareCandidateLift ρ (g i),?_⟩
  intro x hx hV
  have hxNorm : ‖x‖ ≤ M := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hP : torusProjection4 1 (ρ • x) ∈ closedBall (0:UnitTorus) (ρ*M) := by
    have h := unitTorusProjection_dist_le_inf_norm (ρ • x) (0:Coordinates 4)
    have hZero : torusProjection4 1 (0:Coordinates 4) = (0:UnitTorus) := by ext j; rfl
    rw [hZero,sub_zero,norm_smul,Real.norm_of_nonneg hρ.le] at h
    exact Metric.mem_closedBall.mpr (h.trans (mul_le_mul_of_nonneg_left hxNorm hρ.le))
  have hNZ : F (torusProjection4 1 (ρ • x)) ≠ 0 := fun h ↦ hV (by rw [h,mul_zero])
  obtain ⟨y,hy,hNear⟩ := hCover _ hP hNZ
  obtain ⟨j,hj⟩ := hg y hy
  have ht := (mul_le_mul_of_nonneg_left (add_le_add_right hxNorm t) hρ.le).trans_lt hInside
  refine ⟨j,Metric.mem_closedBall.mpr ?_⟩
  change dist x (rareCandidateLift ρ (g j)) ≤ t
  rw [hj]
  exact (rareCandidateLift_dist_le_iff hρ x y ht).mp
    ((Metric.mem_closedBall.mp hNear).trans (mul_le_mul_of_nonneg_left hs hρ.le))

theorem rarePhysicalAddedCoefficient_eq_lastJump {Ω : Type*} [MeasurableSpace Ω]
    {m ρ η B : ℝ} (hm : 0 < m) {n : ℕ} (U : ScreeningPotentialSection Ω)
    (q : Fin (n+1) → ScreeningRadius) (p : Ω × (Fin (n+1) → UnitTorusCandidate))
    (hRadius : (q (Fin.last n)).radius = ρ*η)
    (hWidth : (q (Fin.last n)).width = B*(q (Fin.last n)).radius) (x : Coordinates 4) :
    let Q := q (Fin.last n)
    let w := (screeningLastView p).2
    let V := physicalScreeningOnProduct m hm U (q ∘ Fin.castSucc)
    let energy := screeningEnergy m hm Q V (screeningLastView p).1
    rarePhysicalAddedCoefficient ρ η B Q.delta (fun j ↦ (w.2 j).1) (fun j ↦ (w.2 j).2) energy x =
      ρ^2*physicalScreeningLastJump m hm U q p (torusProjection4 1 (ρ • x)) := by
  intro Q w V energy
  unfold rarePhysicalAddedCoefficient
  rw [← hRadius,← hWidth]
  rfl

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem eventually_rareLaterAddition_physical_morrey_norm_le
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {m B η₀ ω D : ℝ} (hm : 0 < m) (hη₀ : 0 < η₀) (hD : 0 ≤ D)
    (ρ η : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hη : ∀ i, 0 < η i)
    (hρLim : Tendsto ρ l (𝓝 0)) (hηLim : Tendsto η l (𝓝 η₀))
    (n : ι → ℕ) (U : ∀ i, ScreeningPotentialSection (Ω i))
    (q : ∀ i, Fin (n i+1) → ScreeningRadius)
    (sample : ∀ i, Ω i × (Fin (n i+1) → UnitTorusCandidate))
    (hRadius : ∀ i, (q i (Fin.last (n i))).radius = ρ i*η i)
    (hWidth : ∀ i, (q i (Fin.last (n i))).width = B*(q i (Fin.last (n i))).radius)
    (u v : ι → EuclideanRealL2) {N : ℕ} :
    let V (i : ι) (x : UnitTorus) := physicalScreeningLastJump m hm (U i) (q i) (sample i) x
    let A (i : ι) (x : Coordinates 4) := (ρ i)^2*V i (torusProjection4 1 (ρ i • x))
    (∀ᶠ i in l, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), v i x = A i x*u i x) →
    (∀ ε > 0, ∃ M : ℝ, ∀ᶠ i in l, (∫ x in (closedBall 0 M)ᶜ, (u i x)^2) ≤ ε^2) →
    (∀ M ≥ 0, ∀ᶠ i in l, ∃ S : Finset UnitTorus, S.card ≤ N ∧
      ∀ x ∈ closedBall (0:UnitTorus) (ρ i*M), V i x ≠ 0 →
        ∃ y ∈ S, x ∈ closedBall y ((q i (Fin.last (n i))).radius/2)) →
    (∀ᶠ i in l, ∀ x : Coordinates 4, (∫ y in closedBall x η₀, (u i y)^2) ≤ (D*η₀^ω)^2) →
    ∀ ε > 0, ∀ᶠ i in l, ‖v i‖ ≤ (8*Real.sqrt N*D)*η₀^(ω-2)+ε := by
  intro V A hProduct hTight hCover hMorrey
  have hBound : ∀ᶠ i in l, ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖A i x‖ ≤ 8/η₀^2 := by
    filter_upwards [hηLim.eventually (Ioi_mem_nhds (half_lt_self hη₀))] with i hi
    refine ae_of_all _ fun x ↦ ?_
    have h := rarePhysicalAddedCoefficient_eq_lastJump hm (U i) (q i) (sample i) (hRadius i) (hWidth i) x
    refine (show ‖A i x‖ ≤ 2*(η i)⁻¹^2 from by
      change ‖(ρ i)^2*physicalScreeningLastJump m hm (U i) (q i) (sample i) (torusProjection4 1 (ρ i • x))‖ ≤ _
      rw [← h]
      exact norm_rarePhysicalAddedCoefficient_le (hρ i) (hη i) _ _ _ _ _ _).trans ?_
    have hInv := inv_anti₀ (half_pos hη₀) (show η₀/2 ≤ η i from hi.le)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hη i).le) hInv 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    field_simp [hη₀.ne']
    <;> ring
  have hLocal : ∀ M : ℝ, ∀ᶠ i in l, ∃ c : Fin N → Coordinates 4,
      ∀ᵐ x ∂(volume : Measure (Coordinates 4)), x ∈ closedBall 0 M → A i x ≠ 0 →
        ∃ j, x ∈ closedBall (c j) (1*η₀) := by
    intro M
    let M' := max 0 M
    have hM : 0 ≤ M' := le_max_left _ _
    have hSmall : Tendsto (fun i ↦ ρ i*(M'+η₀)) l (𝓝 0) := by
      simpa only [zero_mul] using hρLim.mul_const (M'+η₀)
    have hUpper : η₀ < 2*η₀ := by linarith only [hη₀]
    filter_upwards [hCover M' hM,hηLim.eventually (Iio_mem_nhds hUpper),
      hSmall.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hNear hInside
    obtain ⟨S,hS,hCoverS⟩ := hi
    have hS' (x : UnitTorus) (hx : x ∈ closedBall 0 (ρ i*M')) (h : V i x ≠ 0) :
        ∃ y ∈ S, x ∈ closedBall y (ρ i*(η i/2)) := by
      obtain ⟨y,hy,hNear⟩ := hCoverS x hx h
      refine ⟨y,hy,?_⟩
      simpa only [hRadius i,mul_div_assoc] using hNear
    obtain ⟨c,hc⟩ := exists_rarePhysicalChart_cellCover_of_torus (hρ i)
      ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (show η i ≤ η₀*2 by simpa only [mul_comm] using hNear.le))
      hInside (V i) S hS hS'
    refine ⟨c,ae_of_all _ fun x hx hNZ ↦ ?_⟩
    simpa only [one_mul] using hc x (closedBall_subset_closedBall (le_max_right _ _) hx) hNZ
  exact eventually_rareLaterAddition_morrey_norm_le A u v (A := 1) hη₀ hD (by norm_num)
    hBound hProduct hTight hLocal (hMorrey.mono fun _ h x ↦ by simpa only [one_mul] using h x)

end FixedMass
