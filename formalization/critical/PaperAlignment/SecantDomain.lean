import PaperAlignment.SecantSite

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDomainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ}
def atChord (p z : State) (c : ℝ → ℝ) (t : ℝ) := Chord.atMass p z (t,c t)

theorem ZeroMassTrack.lip (h : v.ZeroMassTrack J R T p z c)
    (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z) :
    ∃ C : ℝ≥0, LipschitzOnWith C (atChord p z c) (Icc 0 1) := by
  obtain ⟨k,hk⟩ := h.1
  obtain ⟨Q,hQ,hp⟩ := (Chord.safe_ends hx hz v.pos).joint_lip w.region.range w.region.small
  let C := (k:ℝ)+Q+‖kinetic z-kinetic p‖
  refine ⟨⟨C,by unfold C; positivity⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro t ht u hu
  have hh := hk.dist_le_mul t u
  rw [Real.dist_eq,Real.dist_eq] at hh
  have hd := (hp t ht u hu 0).1
  have hm : ‖Chord.mat p z t - Chord.mat p z u‖ = ‖kinetic z-kinetic p‖ * |t-u| := by
    rw [Chord.mat,Chord.mat,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  rw [dist_eq_norm,Prod.norm_def,Prod.norm_def,Real.dist_eq]
  change max ‖c t-c u‖ (max ‖(Chord.atMass p z (t,0)).2.1 -
    (Chord.atMass p z (u,0)).2.1‖ ‖Chord.mat p z t-Chord.mat p z u‖) ≤ C*|t-u|
  rw [Real.norm_eq_abs,Real.norm_eq_abs,hm]
  unfold C
  rw [add_mul,add_mul]
  have h₀ : 0 ≤ (k:ℝ)*|t-u| := by positivity
  have h₁ : 0 ≤ Q*|t-u| := by positivity
  have h₂ : 0 ≤ ‖kinetic z-kinetic p‖*|t-u| := by positivity
  exact max_le (by linarith only [hh,h₁,h₂])
    (max_le (by linarith only [hd,h₀,h₂]) (by linarith only [h₀,h₁]))

theorem ZeroMassTrack.into (h : v.ZeroMassTrack J R T p z c)
    (hp : ‖kinetic b-kinetic p‖ ≤ N^(-ε)) (hz : ‖kinetic b-kinetic z‖ ≤ N^(-ε)) :
    MapsTo (atChord p z c) (Icc 0 1) (v.ReadingDomain N J R ε b) := by
  intro t ht
  obtain ⟨_,hs,hi⟩ := h.2 t ht
  refine ⟨hs,fun i hi' y hy _ => (hi.bound _ hi' y hy).le,?_⟩
  change ‖kinetic b-Chord.mat p z t‖ ≤ _
  have he : kinetic b-Chord.mat p z t =
      (1-t) • (kinetic b-kinetic p) + t • (kinetic b-kinetic z) := by
    rw [Chord.mat,sub_smul,one_smul,smul_sub,smul_sub,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hz ht.1)).trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
