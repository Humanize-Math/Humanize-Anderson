import Critical.ResidualAction

/-! Uniform exponential locality of the potential itself on the
physical mesh, including a comparison right up to a mesh point. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance rsLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {β N τ n w R M γ : ℝ} {s : Seed.Setup β} {i : Cutoff} {m : Method s}
  {r : Seed.Mesh s N τ} {B c : ℝ} {d : Kinetic} {a : RealAxis.HeatSymbol}
  {hn : 0 < n} {j : ℕ} {u v : Tape j} {x : UnitTorus}
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator


theorem local_actions (h : m.Profiles) :
    ∃ D C γ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {L B c : ℝ} (i : Cutoff) (r : Seed.Mesh s N (micro L B i)) (d : Kinetic)
      {G : KineticMatrix} (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ)),
      N ≤ i.length → 0 ≤ L → 0 < B → |c-1| ≤ L/i.ε^2 →
      d.D = (matrixKinetic G hG).D → Seed.Principal d → ∀ j < r.k,
      ∀ {w R : ℝ}, 0 < w → r.t j ≤ w^2 → w^2 ≤ 2*r.t (j+1) → D*w ≤ R →
      ∀ {u v : Tape j} {x : UnitTorus}, matchOn j u v x R →
      let Q := m.startAt i r B c d (matrixHeat G hG) hn j j
      ∀ f : H, Inside f x (R/4) → w^2*‖Q.V u f-Q.V v f‖ ≤ C*Real.exp (-(γ*(R/w)))*‖f‖ := by
  obtain ⟨M,γ,hM,hγ,ht⟩ := physical_decisions m h
  obtain ⟨D,hD,hb⟩ := form_budget s hM hγ
  refine ⟨D,2*Cascade.cost s M 1,γ/4,hD,mul_pos (by norm_num) (Cascade.cost_pos s hM zero_lt_one),by positivity,?_⟩
  filter_upwards [ht] with N hN
  intro L B c i r d G hG hn hi hl hB hc hg hp j hj w R hw ht hu hr u v x hx Q f hf
  obtain ⟨h₁,h₂⟩ := hb r hj hw ht hr
  have hform := (hN i r d hG hn hi hl hB hc hg hp j hj).action hj hM hx h₁ f hf
  refine (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans ?_
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ) (Cascade.cost _ _ _),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hform.trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (by norm_num)

end Critical.Shield.Alarm.OffBall.Collar
