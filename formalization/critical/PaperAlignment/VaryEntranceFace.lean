import PaperAlignment.VaryEntranceMate

/-! A common observed mesh for the entire terminal mass interval.
The bound at the last innovation is conditional only on the ordinary
cap on that mesh. It uses the actual measured matrix of the frame. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


open Batch
open Trajectory (Chart)
variable {T U : ℝ} {e : TailRange} {rates : Contact.Rates}
  {ι : Type*} {l : Filter ι} {u : ℝ} {x : ι → VaryEndpoint.Frame}



theorem first_time (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    Tendsto (fun n => (x n).i.stopLength 1) l atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [hw.length.eventually (eventually_ge_atTop (1:ℝ)),
    hw.length.eventually (eventually_ge_atTop (2*t))] with i hi ht
  linarith only [ht,(gate_clock hi).2.1]

theorem first_face (hs : Chart.SeedRange φ (Seed.copy W 0) β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : b.M < J)
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, let f := x n
      ∀ M, f.i.stopLength 1 ≤ M → M ≤ f.i.length →
      ∃ (hn : 0 < (⌊f.i.length⌋₊:ℝ)) (w : Mesh q.setup M (micro (2+1) B f.i)),
      ∀ c ∈ points (b.ends f.i), GateFace W φ m B T (firstSample W φ m B f hn w c) := by
  obtain ⟨D,hD⟩ := hs q
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (Shield.fits q.setup m.width.B)
  have he := ((VaryEndpoint.Window.clock_ratio hw).sub_const 1).abs
  rw [sub_self,abs_zero] at he
  have hb := q.beta
  filter_upwards [hw.length.eventually (eventually_ge_atTop (1:ℝ)),
    (first_time hw).eventually (eventually_ge_atTop D),
    (first_time hw).eventually (eventually_ge_atTop Q),
    hw.length.eventually data.last,hw.width b,hw.root_box,
    hw.small (by norm_num : (0:ℝ) < 1/16),
    he.eventually (ge_mem_nhds (by positivity : 0 < 2*(β/2)/1000))]
    with n hl h₁ h₂ hr hi hnear hp hsmall
  let f := x n
  intro _ M hM hM'
  have hu := (gate_clock hl).2.1.trans (by linarith only [hM] : 2*f.i.stopLength 1 ≤ 2*M)
  have hst := (hD _ (h₁.trans hM) f.i hM' hu f.band.strength).1
  obtain ⟨w⟩ := hst.grid_exists
  refine ⟨hst.good.2.1.1,w,?_⟩
  intro c hc hbefore
  let p' := Vary.atMass f.initial c (hi c hc)
  have htrue : Principal p'.kinetic := recorded_principal _ hp
  have hu' : Half.Domain W φ m 2 B J T (firstSample W φ m B f hst.good.2.1.1 w c) :=
    ⟨hbefore,f.i.length,M,p',w,hst,hQ M (h₂.trans hM) _ hM',htrue,
      box_width φ b f.i hj hc,hsmall,hnear,rfl⟩
  exact ⟨data.bounds.origin _ hu',hr rfl hu'⟩

end Critical.Shield.Method.Vary.MatrixStart
