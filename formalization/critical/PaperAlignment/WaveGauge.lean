import Critical.StripMatch
import Critical.AlarmAlignBody
import Critical.PathFixedRange
import Critical.AlarmTiltRecover

/-! Synchronizing the gauge with the actual recorded grid, with its own
choice of mass, at every sufficiently large dyadic index. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L R A H : ℝ} {q : Plan β} {m : Method q.setup}
open MeanPath
variable {rates : Contact.Rates} {tail : TailRange}


theorem survey_gauges (hr : Trajectory.Chart.SeedRange φ (Seed.copy W 0) β 2 B)
    (hd : β ≤ 10*q.δ) :
    ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N) := by
  obtain ⟨T,ht⟩ := hr q
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (256:ℝ),
    fits q.setup m.width.B] with N hN hn hf
  have hp : 0 < N := by linarith
  have hs (x : Trajectory.Body) := (ht N hN (record hp x).i (record_length hp x).ge
    (by rw [record_length]; linarith) (record hp x).size.strength).1
  have hw := hf _ (record_length hp 0).ge
  rw [record_length] at hw
  exact ⟨⟨hp,hn,hd,hs,hw,(hs 0).grid_exists.some⟩⟩

private theorem eq_sample (p p' : Record.Point N 2)
    (r : Mesh q.setup N (micro (2+1) B p.i))
    (r' : Mesh q.setup N (micro (2+1) B p'.i))
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i)
    (h' : Start φ (Seed.copy W 0) q.setup (2+1) B N p'.i)
    (e : p = p') (hk : r.k = r'.k) (ht : r.t = r'.t) :
    course W φ q m p r h p.c = Tilt.course W φ m p' r' h' p'.c := by
  cases e
  cases r
  cases r'
  cases hk
  cases ht
  rfl

theorem Gauge.box_sample {k : ℕ} (s : Gauge W φ m B (scale k)) (z : Record.Box)
    (hL : 0 ≤ L) (hl : L = 2)
    (r : Mesh q.setup (scale k) (micro (L+1) B (z.point k L hL).i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B (scale k) (z.point k L hL).i) :
    ∃ g : Gauge W φ m B (scale k),
      g.sample (state k z) = Tilt.course W φ m (z.point k L hL) r h (z.point k L hL).c := by
  subst L
  let p := z.point k 2 hL
  obtain ⟨v,hv⟩ := s.adjust p r
  exact ⟨v,eq_sample _ _ _ _ _ _ (state_record k z) (hv (state k z)).1 (hv (state k z)).2⟩

theorem box_safe {k : ℕ} (z : Record.Box) (hL : 0 ≤ L) (hl : L = 2)
    (hc : |(z.point k L hL).c-1| < J*(z.point k L hL).g^2/(z.point k L hL).i.ε^2)
    (hb : |(z.point k L hL).i.y*Real.sqrt z.matrix.det/scale k - 1| ≤ 2*β/1000)
    (hg : matrixCube z.matrix (1/Real.sqrt (scale k))) :
    Trajectory.Body.Safe β J (scale k) (state k z) := by
  subst L
  obtain ⟨hx,hy⟩ := state_window (j:=k) (β:=β) z
    (by rw [z.length]; exact hb) (by rw [z.length]; exact hg)
  refine ⟨state_inside _ _,?_,hx,hy⟩
  have hv := values (scale_pos k) (state k z) (state_inside _ _)
  have he := record_scale (scale_pos k) (state k z)
  rw [state_record] at hv he
  rw [← hv.1,← hv.2.1,← he]
  exact hc

end Critical.Shield.Method.Vary
