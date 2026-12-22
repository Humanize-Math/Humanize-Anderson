import Critical.ContactUniform
import PaperAlignment.ShapeSupplyMargin
import PaperAlignment.ShapeSweepClip

/-! A common clipping threshold for the recorded experiments.
All grid, collar and tail allowances are chosen before the shape. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance instShapeExitRange : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β L B : ℝ} (q : Plan β) (m : Method q.setup)
open Trajectory.FirstContact
open TwoLoop.Return.FinitePart Set

theorem segment_contact_ranges :
    ∀ᶠ B in atTop, ∀ {β L K : ℝ} (q : Plan β) (m : Method q.setup) (f : UnitTorusL2),
      0 ≤ L → 88 ≤ K → m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B →
    ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1), ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      Record.Corridor i.length i → m.ContactRange W (segment φ ψ t ht) q f K L B N i := by
  obtain ⟨B₀,h₀⟩ := eventually_atTop.mp (segment_rare φ ψ W (by norm_num : (0:ℝ) < 180))
  filter_upwards [eventually_ge_atTop (2*B₀),eventually_ge_atTop (1:ℝ)] with B hB hb'
  intro β L K q m f hl hp basis
  have hb := zero_lt_one.trans_le hb'
  obtain ⟨T,hT⟩ := h₀ (B/2) (by linarith only [hB])
  obtain ⟨C⟩ := constants m (enlarge (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B))
  have hD : 0 ≤ uniformCost := by unfold uniformCost; positivity
  obtain ⟨D,h₁⟩ := eventually_atTop.mp (C.tuning.and
    ((Node.large (4*q.R) uniformCost q.δ q.pos hD).and
    ((Node.small_bounds (4*q.R) uniformCost q.δ q.pos hD).and (small_floor hl hb))))
  filter_upwards [scalar_allowance f hD q.pos q.spread hp,
    Collar.grid q m (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hl hb basis.power,
    m.supply_failure W hl hb,eventually_ge_atTop T,eventually_ge_atTop (D+1),
    eventually_ge_atTop (1:ℝ)] with N hpoly hg hf h₃ h₄ h₅
  intro t ht i hi hu hs
  have hn := h₁ (⌊i.length⌋₊:ℝ) (by linarith only [hi,h₄,Nat.lt_floor_add_one i.length])
  have ha : Collar.Grid q m (segment φ ψ t ht) N i ⌊i.length⌋₊ L B := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hg i hi hu hs
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  exact ⟨ha,h₅,hn.2.2.1,hn.2.1,hpoly ha.rate.first ha.rate.scale ha.high,
    hn.2.2.2 (i := i) rfl ha.rate.first ha.rate.scale le_rfl,
    ⟨C,hn.1⟩,hf (segment φ ψ t ht) i hi hu
      ((hT i (h₃.trans hi) hs.strength ht).trans (Real.exp_le_exp.mpr (by linarith only [hi])))⟩

open Alarm
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem segment_evidence (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {L K : ℝ} (q : Plan β) (m : Method q.setup) (f : UnitTorusL2),
      0 ≤ L → 88 ≤ K → q.setup.loss.K ≤ K → β ≤ 10*q.δ →
      2*Real.exp (1/2)+1+auxCost f (contactBound β) ≤ K →
      Trajectory.RealProbe f → MovingProbes m → m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (L+1) B →
    ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1), m.EvidenceOn W (segment φ ψ t ht) q L B K f N := by
  obtain ⟨B₀,_,h₀⟩ := segment_start (β := β) φ ψ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀,segment_contact_ranges W φ ψ] with B hB hb
  intro L K q m f hL hK hk hd cost hf hm basis
  have hl : 0 ≤ L + 1 := by positivity
  obtain ⟨T,ht⟩ := h₀ B hB q.setup (L+1) hl
  filter_upwards [eventually_ge_atTop T,hb q m f hl hK basis] with N hN ha
  intro t hv p hp hh R hR
  have lo : N ≤ p.i.length := p.size.length.ge
  have hi : p.i.length ≤ 2*N := by linarith only [p.i.length_pos,p.size.length]
  have hc : Record.Corridor p.i.length p.i := by rw [p.size.length]; exact p.size
  have basis' : m.ReadyBasis (segment φ ψ t hv) (L+1) B :=
    ⟨basis.power,basis.spread,basis.normalized⟩
  exact m.hit_evidence W (segment φ ψ t hv) q p (ht _ hN p.i lo hi p.size.strength hv)
    hf basis' hm (ha hv p.i lo hi hc)
    (recorded_principal p hp) hd hk cost hh hR

end Critical.Shield.Method
end
