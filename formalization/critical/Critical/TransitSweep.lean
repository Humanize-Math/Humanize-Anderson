import Critical.TransitReleased
import Critical.TransitOriginal

/-! Uniform survival at the original observation mesh for every
bounded displacement from the selected launch mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSweepInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


variable {H T : ℝ} {e : TailRange} {b : MassBox φ}
  [StandardBorelSpace Ω] [Nonempty Ω]

open Critical.Shooting

theorem released_launch (data : Tilt.Data W φ m 2 B J T rates e H)
    (hj : b.M < J) (ht : 5*b.B < T) (ha : T ≤ A) (u U : ℝ) :
    ∀ᶠ i in Cutoff.approach u, ∀ t : Launch W i b, t.Measured m 2 B J A →
      ∀ c ∈ points (b.ends i), |c| ≤ 2*Real.exp (2*i.length) → |t.F c| ≤ 17/20*b.B →
      ∀ a : ℝ, |a| ≤ U →
        let x := c+i.width*a
        x ∈ points (b.ends i) → |x| ≤ 2*Real.exp (2*i.length) → |t.F x| ≤ b.B := by
  have hw := (Cutoff.width_tendsto (u := u)).mul_const U
  rw [zero_mul] at hw
  have hb : 0 < 2*(β/2)/1000 := by have := q.beta; positivity
  filter_upwards [Cutoff.length_tendsto.eventually (data.release_at b.pos.1 ht ha),
    Cutoff.length_tendsto.eventually (Shield.fits q.setup m.width.B),Seed.defect hb,
    hw.eventually (ge_mem_nhds (Real.sqrt_pos.mpr (half_pos q.beta)))] with i hi hf hd hnear
  intro t h c hc hc' hu a h₁ x hx hx'
  obtain ⟨N,p,r,h',hp,hG,he⟩ := h
  have hn := p.size.length
  rw [hp] at hn
  subst N
  let w := atMass p c hc'
  have hr : matrixCube p.G (1/Real.sqrt p.i.length) := by
    rw [hG]
    intro j k
    rw [sub_self,abs_zero]
    positivity
  have hpr : Principal p.kinetic := by
    apply recorded_principal
    rw [hG]
    intro j k
    rw [sub_self,abs_zero]
    norm_num
  have hh : |p.i.y*Real.sqrt p.G.det/p.i.length-1| ≤ 2*(β/2)/1000 := by
    rw [hp,hG,Matrix.det_one,Real.sqrt_one,mul_one]
    exact hd
  have hw' : |c-x| ≤ Real.sqrt (β/2) := by
    unfold x
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos i.width_pos]
    exact (mul_le_mul_of_nonneg_left h₁ i.width_pos.le).trans hnear
  have hm (z) (hz : z ∈ points (b.ends i)) : |z-1| < J*w.g^2/w.i.ε^2 := by
    change |z-1| < J*p.i.variance/p.i.ε^2
    rw [hp]
    exact box_width φ b i hj hz
  have hl := hi w r h' (hf p.i p.size.length.ge) hpr hh hr (hm _ hc) _ hu
    ((he c hc).2.2 (hu.trans (by linarith only [b.pos.1]))) x hx' hw' (hm _ hx)
  rw [(he x hx).2.1]
  exact hl

end Critical.Shield.Method.Vary
