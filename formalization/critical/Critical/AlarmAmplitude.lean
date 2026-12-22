import Critical.AlarmMesh

/-! A finite deterministic amplitude bound at the mesoscopic cut.
It is only used for measurability and integrability; it need not be
uniform in the cutoff in this argument. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {cells : ℕ → ℕ} {layers : ∀ i, CutLayer Z (cells i)}
  {z : Z} {k : ℕ} {D δ B : ℝ}

theorem amplitude (h : Run layers z k D δ B) (j : ℕ) (hj : j ≤ k) :
    ‖(layers j).start.V z‖ ≤ B/h.τ := by
  let a i := 4*(layers i).M/(layers i).t
  have hp (i : ℕ) : 0 ≤ a i :=
    div_nonneg (mul_nonneg (by norm_num) (layers i).amplitude) (layers i).time.le
  have hv : ‖(layers j).start.V z‖ ≤ ‖(layers 0).start.V z‖ + ∑ i ∈ Finset.range j, a i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [h.potential_update j hj,Finset.sum_range_succ,← add_assoc]
      exact (norm_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hj)) (h.increment j hj))
  apply (le_div_iff₀ h.time).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hv h.time.le).trans ?_
  rw [mul_add]
  exact (add_le_add h.clipped (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun i _ _ => hp i))
    h.time.le)).trans h.budget

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L N c x : ℝ} {i : Cutoff} {G : KineticMatrix} (hG : matrixCube G (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)

include fit start hp hm in
theorem physical_bound (x : ℝ) (ω : Space Ω) (j : ℕ) (hj : j ≤ r.k) :
    ‖((physical W φ m L B N i c x hG hn r).pre j).V ω‖ ≤ q.setup.potential/micro L B i := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  exact amplitude run j hj

end Critical.Shield.Alarm

