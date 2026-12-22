import Critical.TransitGateInitial
import Critical.TransitGateFinish

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateEntryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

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

open MeanPath


variable {M N c R ζ T u U : ℝ} {e : TailRange} {rates : Contact.Rates}
  {hn : 0 < (⌊i.length⌋₊:ℝ)} {w : Mesh s.setup M (micro (2+1) B i)}

/-- Initial meshes are arbitrary, and can stop at any radius between
the first measurement and the original cutoff. -/
def GateEntry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B T : ℝ)
    (i : Cutoff) (c U : ℝ) : Prop :=
  ∀ M : ℝ, i.stopLength 1 ≤ M → M ≤ i.length →
  ∃ (hn : 0 < (⌊i.length⌋₊:ℝ)) (w : Mesh s.setup M (micro (2+1) B i)),
    ∀ a : ℝ, |a| ≤ U → GateFace W φ m B T (entrance W φ m B i hn w (c+i.width*a))

include z in
theorem gate_entry_eventually (hs : Chart.SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J T rates e (|m.badRate|+12))
    (hj : b.M ≤ J)
    (history : ∀ᶠ i in Cutoff.approach u, Nonempty ((p.plan f A i).History b (Seed.copy W 0) i)) :
    ∀ᶠ i in Cutoff.approach u, GateEntry W φ m B T i (p.plan f A i).base U := by
  let v := p.installed f A z J
  obtain ⟨D,hD⟩ := hs s
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp (Shield.fits s.setup m.width.B)
  have hd : 0 < 2*(d.s.β/2)/1000 := by have := s.beta; positivity
  have hmass := Chart.shot_mass (q := v) history hj U
  filter_upwards [history,b.faces (Seed.copy W 0),Trajectory.Plan.corridor b (Seed.copy W 0) U,
    v.terminal_interval φ b (by change (0:ℝ) < 2; norm_num),Chart.terminal_corridor,
    Seed.defect hd,hmass,Cutoff.length_tendsto.eventually (eventually_ge_atTop (1:ℝ)),
    (gate_limit u).eventually (eventually_ge_atTop D),
    (gate_limit u).eventually (eventually_ge_atTop Q),
    Cutoff.length_tendsto.eventually data.last] with i hist hface hc hi hcorr hsmall hm hl h₁ h₂ hr
  intro M hM hM'
  have hu := (gate_clock hl).2.1.trans (by linarith only [hM] : 2*i.stopLength 1 ≤ 2*M)
  have hst := (hD _ (h₁.trans hM) i hM' hu hcorr.strength).1
  obtain ⟨w⟩ := hst.grid_exists
  refine ⟨hst.good.2.1.1,w,?_⟩
  intro a ha hbefore
  let c := (p.plan f A i).base+i.width*a
  have hbox : |c| ≤ 2*Real.exp (2*i.length) := by
    have hh := hc _ hist.some (hist.some.ready hface).1 a ha
    rw [hist.some.box] at hh
    exact hi _ ⟨hh.1.le,hh.2.le⟩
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
    refine ⟨hbefore,i.length,M,p',w,hst,hQ M (h₂.trans hM) _ hM',htrue,hm a ha,
      by rwa [he],hnear,?_⟩
    change _ = Alarm.physical W φ m (2+1) B _ i _ (p'.i.y*Real.sqrt p'.G.det/p'.i.length-1)
      (matrixCube_of_upper p'.symm p'.cube) _ _
    rw [he]
    rfl
  exact ⟨data.bounds.origin _ hu,hr rfl hu⟩

end Batch
end Critical.Shield.Method.Vary
