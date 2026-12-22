import Critical.NodePower
import Critical.NodePatch
import Critical.NodeCount
import Critical.NodeSmall
import Critical.CollarTransfer
import Critical.CollarTuned
import Critical.LocalBasis
import Critical.LocalFailures
import Critical.ScalarPlan

/-! A uniform threshold for all grid nodes, mesh layers and sites.
The choice of the strip precedes the choice of a recorded point. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c L B : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)

structure NodeRange (L B : ℝ) (j : ℕ) (i : Cutoff) : Prop where
  grid : Collar.Grid q m φ (scale j) i ⌊i.length⌋₊ L B
  start : 1 ≤ scale j
  small : Node.Small d.s j
  large : Node.Large (4*q.R) uniformCost q.δ ⌊i.length⌋₊
  power : Node.multiplier uniformCost q.δ*(⌊i.length⌋₊:ℝ)^58 ≤
    (Node.overlap q.R (scale j))⁻¹*(scale j)^d.power
  constant : ∃ C : Constants m (enlarge (m.separation φ L B)), C.tuned ⌊i.length⌋₊
  failures : ∀ (r : Mesh q.setup (scale j) (micro L B i)) (k : ℕ), k < r.k →
    ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles k).n}
    (z : Parametrization (m.pairLaw W φ i r k t ⌊i.length⌋₊ p₀)),
      z.ν.real (m.rejected W φ i r B k z) ≤ Real.exp (-179*scale j)

theorem ranges :
    ∀ᶠ B in atTop, ∀ {c L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup),
      0 ≤ L → 63 ≤ d.power → m.ReadyBasis φ L B →
    ∀ᶠ j in atTop, ∀ i : Cutoff, scale j ≤ i.length → i.length ≤ 2*scale j →
      Record.Corridor i.length i → m.NodeRange W φ d q L B j i := by
  obtain ⟨B₀,h₀,T,hT⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro c L d q m hl hp basis
  have hb := h₀.trans_le hB
  obtain ⟨C⟩ := constants m (enlarge (m.separation φ L B))
  have hD : 0 ≤ uniformCost := by unfold uniformCost; positivity
  obtain ⟨D,h₁⟩ := eventually_atTop.mp (C.tuning.and (Node.large (4*q.R) uniformCost q.δ q.pos hD))
  have h₂ := Node.polynomial q.spread (Node.multiplier_nonneg q.pos hD) hp
  filter_upwards [Node.small d.s,scale_tendsto.eventually h₂,
    scale_tendsto.eventually (Collar.grid q m φ hl hb basis.power),
    scale_tendsto.eventually (m.failure_budget W φ hl hb),
    scale_tendsto.eventually (eventually_ge_atTop T),
    scale_tendsto.eventually (eventually_ge_atTop (D+1)),
    scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with j hj hpoly hg hf h₃ h₄ h₅
  intro i hi hu hs
  have hn := h₁ (⌊i.length⌋₊:ℝ) (by linarith only [hi,h₄,Nat.lt_floor_add_one i.length])
  exact ⟨hg i hi hu hs,h₅,hj,hn.2,hpoly _ (Nat.cast_nonneg _) ((Nat.floor_le i.length_pos.le).trans hu),
    ⟨C,hn.1⟩,hf i hi hu (hT B hB _ h₃ i hi hs.strength)⟩

end Critical.Shield.Method
