import PaperAlignment.VaryEntranceFace
import Critical.TransitFaceBetween

/-! The two active masses share one continuous signal at the upper cut.
All entrance meshes are controlled, including the radial choice of the chart. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteFacesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting Trajectory.Chart

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}



open Batch
open Trajectory (Chart)
variable {e : TailRange} {rates : Contact.Rates}

theorem top_faces (hs : Chart.SeedRange φ (Seed.copy W 0) β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : b.M < J)
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G)) :
    ∀ᶠ n in l, let f := x n
      ∀ M, f.i.stopLength 1 ≤ M → M ≤ f.i.length →
      ∃ (hn : 0 < (⌊f.i.length⌋₊:ℝ)), Nonempty (Mesh q.setup M (micro (2+1) B f.i)) ∧
      ∀ w : Mesh q.setup M (micro (2+1) B f.i), ∀ c ∈ points (b.ends f.i), GateFace W φ m B T (firstSample W φ m B f hn w c) := by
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
  refine ⟨hst.good.2.1.1,hst.grid_exists,?_⟩
  intro w c hc hbefore
  let p' := Vary.atMass f.initial c (hi c hc)
  have htrue : Principal p'.kinetic := recorded_principal _ hp
  have hu' : Half.Domain W φ m 2 B J T (firstSample W φ m B f hst.good.2.1.1 w c) :=
    ⟨hbefore,f.i.length,M,p',w,hst,hQ M (h₂.trans hM) _ hM',htrue,
      box_width φ b f.i hj hc,hsmall,hnear,rfl⟩
  exact ⟨data.bounds.origin _ hu',hr rfl hu'⟩

variable {c x : ℝ}

theorem top_signals (hh : GateWindow W φ m B J (2*b.B) (scale f.i.last))
    (hlarge : 100 < 2*b.B) (hi : 1 ≤ f.i.length)
    (g : Gauge W φ m.half B f.i.length)
    (hs : ∀ t ∈ points (b.ends f.i), Trajectory.Body.Safe (β/2) J f.i.length (f.body t))
    (hc : c ∈ points (b.ends f.i)) (hx : x ∈ points (b.ends f.i))
    (hsize : rates.height φ (β/2/2) R ≤ b.B/10)
    (hact' : ActivePoint φ W q.half.half m.half.half B R rates
      (record f.i.length_pos (f.body c)))
    (hact : ActivePoint φ W q.half.half m.half.half B R rates
      (record f.i.length_pos (f.body x))) :
    ∃ F : ℝ → ℝ, ContinuousOn F (points (b.ends f.i)) ∧
      (∀ t ∈ points (b.ends f.i), CutSignal (g.sample (f.body t)) P
        (2*b.B) (-β*scale f.i.last) (F t)) ∧
      |F c| ≤ 7/8*(2*b.B) ∧ |F x| ≤ 7/8*(2*b.B) := by
  obtain ⟨hl,hu⟩ := f.i.dyadic hi
  obtain ⟨F,hF,hcut⟩ := hh.signals hlarge hl hu.le g ⟨c,hc⟩
    (f.body_cont).continuousOn hs
  have hr : 0 < 2*b.B := by linarith only [hlarge]
  have aux (x : ℝ) (hx : x ∈ points (b.ends f.i))
      (hact : ActivePoint φ W q.half.half m.half.half B R rates
        (record f.i.length_pos (f.body x))) : |F x| ≤ 7/8*(2*b.B) := by
    apply (hcut x hx).within hr
    intro j hj t ht ht'
    have ha := hh.at_first hl hu.le g (hs x hx)
    exact (g.scanned_at hu hact j (hj.trans ha.bound) t ht ht').le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hsize,hr])
        (g.sample (f.body x)).i.variance_pos.le)
  exact ⟨F,hF,hcut,aux c hc hact',aux x hx hact⟩

end Critical.Shield.Method.Vary.MatrixStart
