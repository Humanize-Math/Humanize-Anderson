import Critical.ContactCeiling
import Critical.NodeThreshold

/-! A uniform threshold for all contact radii. The scalar test
and the polynomial constant are fixed before the cutoff. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β L B : ℝ} (q : Plan β) (m : Method q.setup)
open Trajectory.FirstContact

structure ContactRange (f : UnitTorusL2) (K L B N : ℝ) (i : Cutoff) : Prop where
  grid : Collar.Grid q m φ N i ⌊i.length⌋₊ L B
  start : 1 ≤ N
  small : Node.SmallBounds (4*q.R) uniformCost q.δ ⌊i.length⌋₊
  large : Node.Large (4*q.R) uniformCost q.δ ⌊i.length⌋₊
  budget : 11*scoreCost f uniformCost q.δ ⌊i.length⌋₊ (coupling i.strength i.ε)*Node.overlap q.R N*
      (((coupling i.strength i.ε)^5)⁻¹)^2 ≤ K*N^K
  floor : (micro L B i/2)⁻¹*((coupling i.strength i.ε)^5)⁻¹ ≤ Real.exp (5*(⌊i.length⌋₊:ℝ))
  constant : ∃ C : Constants m (enlarge (m.separation φ L B)), C.tuned ⌊i.length⌋₊
  failures : ∀ (r : Mesh q.setup N (micro L B i)) (k : ℕ), k < r.k →
    ∀ {p₀ : ℝ}, p₀ ∈ Set.Icc (0:ℝ) 1 → ∀ {t : Fin (r.tiles k).n}
    (z : Parametrization (m.pairLaw W φ i r k t ⌊i.length⌋₊ p₀)),
      z.ν.real (m.rejected W φ i r B k z) ≤ Real.exp (-179*N)

theorem contact_ranges :
    ∀ᶠ B in atTop, ∀ {β L K : ℝ} (q : Plan β) (m : Method q.setup) (f : UnitTorusL2),
      0 ≤ L → 88 ≤ K → m.ReadyBasis φ L B →
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i → m.ContactRange W φ q f K L B N i := by
  obtain ⟨B₀,h₀,T,hT⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro β L K q m f hl hp basis
  have hb := h₀.trans_le hB
  obtain ⟨C⟩ := constants m (enlarge (m.separation φ L B))
  have hD : 0 ≤ uniformCost := by unfold uniformCost; positivity
  obtain ⟨D,h₁⟩ := eventually_atTop.mp (C.tuning.and
    ((Node.large (4*q.R) uniformCost q.δ q.pos hD).and
    ((Node.small_bounds (4*q.R) uniformCost q.δ q.pos hD).and (small_floor hl hb))))
  filter_upwards [scalar_allowance f hD q.pos q.spread hp,Collar.grid q m φ hl hb basis.power,
    m.failure_budget W φ hl hb,eventually_ge_atTop T,eventually_ge_atTop (D+1),
    eventually_ge_atTop (1:ℝ)] with N hpoly hg hf h₃ h₄ h₅
  intro i hi hu hs
  have hn := h₁ (⌊i.length⌋₊:ℝ) (by linarith only [hi,h₄,Nat.lt_floor_add_one i.length])
  have ha := hg i hi hu hs
  exact ⟨ha,h₅,hn.2.2.1,hn.2.1,hpoly ha.rate.first ha.rate.scale ha.high,
    hn.2.2.2 (i := i) rfl ha.rate.first ha.rate.scale le_rfl,
    ⟨C,hn.1⟩,hf i hi hu (hT B hB _ h₃ i hi hs.strength)⟩

end Critical.Shield.Method
