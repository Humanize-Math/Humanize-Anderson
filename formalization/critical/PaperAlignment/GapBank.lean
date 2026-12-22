import PaperAlignment.GapLists

/-! Locality in the actual table construction. Both the exact range and
exponential modulus are fixed before the table size. Only the threshold
on the initial macroscopic parameter may depend on the chosen table. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {D : ℝ}

theorem gap_list_decisions (hb : 0 ≤ D) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (ℓ : Direct.List) (k : ℕ),
      ∀ᶠ N : ℝ in atTop, ∀ {L B c : ℝ} (i : Cutoff) (r : Mesh q.setup N (micro L B i))
        (d : Kinetic) {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d →
      ∀ j < r.k, ∀ {U : ℝ} {x : UnitTorus} {u v : Space Ω},
      let R := U * Real.sqrt (r.t (j+1))
      (∀ z ∈ testing R x, (Resampling.field φ (Seed.copy W 0) i u z).re =
        (Resampling.field φ (Seed.copy W 0) i v z).re) →
      (∀ t ≤ j, ∀ z ∈ testing R x, m.auxValue W r t u z = m.auxValue W r t v z) →
      (method hb ℓ k m).PhysicalDecisions W φ i r B c d (matrixHeat G hG) hn j
        (if m.dependency*(⌊i.length⌋₊:ℝ) ≤ U then 0 else C * Real.exp (-γ*U)) u v x := by
  obtain ⟨C,γ,hC,hγ,h⟩ := m.lists_locality (ceiling D) zero_lt_one
  obtain ⟨T,ht⟩ := q.setup.good
  have hπ : ∀ᶠ w : ℝ in 𝓝[>] 0, 2*Real.pi*w ≤ 1 := by
    have hh : ∀ᶠ w : ℝ in 𝓝[>] 0, w < 1/(2*Real.pi) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    filter_upwards [hh] with w hw
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp hw).le
  refine ⟨C,γ,hC,hγ,?_⟩
  intro ℓ k
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ),fits q.setup m.width.B,
    meshes (common hb ℓ k m) q.setup,meshes hπ q.setup] with N hN h₁ hfit hv hw
  intro L B c i r d G hG hn hi hl hB hm hg hp j hj U x u v R h₀ he
  let m' := method hb ℓ k m
  let n : ℝ := ⌊i.length⌋₊
  split
  · rename_i hU
    have hn' : 1 ≤ n := by
      unfold n
      exact_mod_cast (show 1 ≤ ⌊i.length⌋₊ from Nat.floor_pos.mpr (h₁.trans hi))
    have hR : m'.dependency*n*Real.sqrt (r.t (j+1)) ≤ R :=
      mul_le_mul_of_nonneg_right hU (Real.sqrt_nonneg _)
    have hin : m'.neighborhood r n j x ⊆ testing R x :=
      Metric.closedBall_subset_closedBall hR
    have hx : x ∈ m'.neighborhood r n j x :=
      show dist x x ≤ m'.dependency*n*Real.sqrt (r.t (j+1)) from
        by rw [dist_self]; exact mul_nonneg (mul_pos m'.dependency_pos hn).le (Real.sqrt_nonneg _)
    obtain ⟨hf,_,ha⟩ := m'.physical_local W φ B i c d r (matrixHeat G hG) hn hn' hj
      (u := u) (v := v) (x := x)
      (fun z hz => clipped_eq _ _ _ _ (h₀ z (hin hz)))
      (fun t ht z hz => he t ht.le z (hin hz)) (he j le_rfl x (hin hx))
    have heq {a b : ℝ} (h : a = b) : |a-b| ≤ 0 := by rw [h,sub_self,abs_zero]
    exact ⟨heq hf,heq ha⟩
  · have hh := h (bank hb ℓ k).tests i r d hG hn (hfit i hi) (ht N hN i hi) hl hB hm hg hp
      (hw r) (hv r) j hj (U := U) (x := x)
      (data_match (m := m') h₀ he)
    exact hh.physical

#print axioms gap_list_decisions
end Critical.Shield.Alarm.Selection
