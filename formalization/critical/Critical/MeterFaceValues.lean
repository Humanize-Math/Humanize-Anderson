import Critical.MeterFaceGain
import Critical.MeterRatios
import Critical.ClockTimeMeter

/-! Simultaneous estimates for the physical variance and all
entries of the effective matrix at the observation time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalFacesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge
open TwoLoop.Physical TwoLoop.Return

variable {tail : TailRange}

def observedVar (s : Gauge W φ m B L) (x : State) (j : ℕ) (u : ℝ) :=
  ProbabilityTheory.variance (Alarm.Kernel.constant (courseField (s.sample x) j u)) (supply P)

theorem variance_on_arc {scope : Course (Space Ω) m → Prop}
    {w : Visit (supply P) scope} (h : w.Retained) (he : w.p = s.sample x)
    (hv : ObservedRecord W φ q m 2 B J rates w.p w.j)
    (hj : j ≤ h.k) (ha : t ∈ Icc (h.logRadius j) (h.logRadius (j+1))) :
    s.observedVar x j t = h.profile j t := by
  rw [observedVar,← he,retained_field hv.1.origin h hj ha]
  rfl

theorem matrix_change {f g : Grid 4 → ℝ} {a : ℝ}
    (hd : ∀ i j, |TwoLoop.Physical.diff f i j-TwoLoop.Physical.diff g i j| ≤ a)
    (G : KineticMatrix) (i j : Fin 4) :
    |(G+TwoLoop.Physical.matrix f) i j - (G+TwoLoop.Physical.matrix g) i j| ≤ 2*a := by
  have ha := (abs_nonneg _).trans (hd i i)
  rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_left_eq_sub]
  simp only [TwoLoop.Physical.matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · exact (hd i i).trans (by linarith only [ha])
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hd i i),abs_le.mp (hd j j),abs_le.mp (hd i j),ha]

def FaceValues (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N H : ℝ) : Prop :=
  ∀ {M L : ℝ} (g : Gauge W φ m B M) {x : State},
    N ≤ M → M ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J M x →
    Through (g.sample x) P (-β*L) R →
    ∀ i < (g.sample x).r.k, ∀ j < (g.sample x).r.k,
      -N/100 ∈ (g.sample x).r.arc i → -N/100 ∈ (g.sample x).r.arc j →
      1/(4*N) ≤ g.observedVar x j (-N/100) ∧
      |g.observedVar x j (-N/100)-g.observedVar x i (-N/100)| ≤ H ∧
      ∀ k l, |g.observedMatrix x j (-N/100) k l-g.observedMatrix x i (-N/100) k l| ≤ 2*H

theorem face_values (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ {R : ℝ} {a : Trajectory.Rules},
      Gain W φ m B J R (rates.height φ β J) N a →
      FaceValues W φ m B J R N (Real.exp (-(c*N))) := by
  obtain ⟨c,hc,he⟩ := h.face_gain (scope:=fun _ => True) d
  refine ⟨c,hc,?_⟩
  filter_upwards [Mesh.log_clearance,eventually_ge_atTop (1024:ℝ),he,
    h.profile_uniform (scope:=fun _ => True) hb d] with N hlog hn he hp
  intro R a hg M L g x hM hL hN hx hs i ii j jj hi' hj'
  have hu := hL.trans hN
  have hi := hg.inward g hM hx
  obtain ⟨v,r,heq,hy,_,hr,_⟩ := timed_visit hb hβ hn hM hu hL
    (by linarith only [hN,hM]) le_rfl (by linarith only [hn])
    (hlog hM hu (by linarith only [hn])) hx hi hs
  have hv := time_record hx hi hs heq hy
  have hu' : -N/100 ≤ r.logRadius (r.k+1) := by linarith only [hn,hr]
  obtain ⟨i₁,i₂,i₃⟩ := observed_on_arc r heq hv ii hi' hu'
  obtain ⟨j₁,j₂,j₃⟩ := observed_on_arc r heq hv jj hj' hu'
  have hm : v.p.i.length = M := by rw [heq,g.at_length]
  have hl := hM.trans_eq hm.symm
  obtain ⟨h₁,h₂⟩ := he v hl hv r i i₁ j j₁ _ i₂ j₂
  rw [variance_on_arc r heq hv j₁ j₂,variance_on_arc r heq hv i₁ i₂]
  refine ⟨le_trans ?_ (hp v hl hv r j j₁ _ j₂).1,h₁,?_⟩
  · rw [hm,div_le_div_iff₀ (by linarith only [hn]) g.pos]
    linarith only [hu]
  intro k l
  rw [observedMatrix,observedMatrix,j₃,i₃]
  exact matrix_change h₂ _ k l

end Gauge
end Critical.Shield.Method.Vary
