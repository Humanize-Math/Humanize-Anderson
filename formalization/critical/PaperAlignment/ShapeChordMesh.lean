import PaperAlignment.ShapeChordStart
import Critical.StripGauge

/-! A single microscopic mesh throughout a segment. The schedule and
its time labels are fixed before the choice of shape. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body

structure ShapeGauges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) where
  pos : 0 < N
  grid : Mesh q.setup N (micro (2+1) B (record pos 0).i)
  chart : ∀ h : ℝ, ∀ hh : h ∈ Icc (0:ℝ) 1, Gauge W (segment φ ψ h hh) m B N
  shared : ∀ h hh, (chart h hh).grid = grid

theorem ShapeGauges.exists_large (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), β ≤ 10*q.δ →
      ∀ᶠ N in atTop, Nonempty (ShapeGauges W φ ψ m B N) := by
  obtain ⟨B₀,_,h⟩ := segment_start (β:=β) φ ψ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀] with B hB
  intro q m hd
  obtain ⟨T,ht⟩ := h B hB q.setup (2+1) (by norm_num)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (256:ℝ),
    fits q.setup m.width.B] with N hN hn hf
  have hp : 0 < N := by linarith
  have hs (x : State) {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) := ht N hN (record hp x).i (record_length hp x).ge
    (by rw [record_length]; linarith) (record hp x).size.strength hh
  have hw := hf _ (record_length hp 0).ge
  rw [record_length] at hw
  let r := (hs 0 (h:=0) ⟨le_rfl,zero_le_one⟩).grid_exists.some
  exact ⟨⟨hp,r,fun u hu => ⟨hp,hn,hd,fun x => hs x hu,hw,r⟩,fun _ _ => rfl⟩⟩

end Critical.Shield.Method.Vary
end