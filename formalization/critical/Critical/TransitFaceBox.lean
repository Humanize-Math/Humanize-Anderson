import Critical.TransitFacePrice
import Critical.TransitScanTop

/-! A uniform origin and jump estimate over the full terminal
mass box. The dyadic mesh can be selected independently of the mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitFaceBoxInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath




variable {rates : Contact.Rates} {u : ℝ}


variable {T : ℝ} {e : TailRange}

def FaceBox (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B T : ℝ) (b : MassBox φ)
    (i : Cutoff) : Prop :=
  ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (w : Mesh s.setup (scale i.last) (micro (2+1) B i)),
    ∀ c ∈ Critical.Shooting.points (b.ends i), GateFace W φ m B T (entrance W φ m B i hn w c)

include p f A z in
theorem face_box (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : b.M < J) (u : ℝ) :
    ∀ᶠ i in Cutoff.approach u, FaceBox W φ m B T b i := by
  let v := p.installed f A z J
  obtain ⟨D,hD⟩ := hs s
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  have hd : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  filter_upwards [interval_width b u,Chart.terminal_corridor,
    Seed.defect hd,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    (gate_limit u).eventually (eventually_ge_atTop D),
    (gate_limit u).eventually (eventually_ge_atTop Q),
    Cutoff.length_tendsto.eventually data.last] with i hi hcorr hsmall hl h₁ h₂ hr
  intro hn w c hc hbefore
  let M := scale i.last
  have hM := (gate_clock hl).2.2
  obtain ⟨hM',hu⟩ := i.dyadic hl
  have hst := (hD _ (h₁.trans hM) i hM' hu.le hcorr.strength).1
  have hbox := hi c hc
  let p' := v.terminalPoint i c hcorr hbox
  have he : p'.i.y*Real.sqrt p'.G.det/p'.i.length-1 = i.y/i.length-1 := by
    simp only [p',Chart.terminalPoint,Matrix.det_one,Real.sqrt_one,mul_one]
  have htrue : Seed.Principal p'.kinetic := Seed.free_principal
  have hnear : matrixCube p'.G (1/Real.sqrt p'.i.length) := by
    intro l k
    change |(1 : KineticMatrix) l k - (1:KineticMatrix) l k| ≤ _
    rw [sub_self,abs_zero]
    positivity
  have hu : Half.Domain W φ m 2 B J T (entrance W φ m B i hst.good.2.1.1 w c) := by
    refine ⟨hbefore,i.length,M,p',w,hst,hQ M (h₂.trans hM) _ hM',htrue,box_width φ b i hj hc,
      by rwa [he],hnear,?_⟩
    change _ = Alarm.physical W φ m (2+1) B _ i _ (p'.i.y*Real.sqrt p'.G.det/p'.i.length-1)
      (matrixCube_of_upper p'.symm p'.cube) _ _
    rw [he]
    rfl
  exact ⟨data.bounds.origin _ hu,hr rfl hu⟩


end Batch
end Critical.Shield.Method.Vary
