import PaperAlignment.SecantReduction

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantEqualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


theorem coupling_error (hn : 2 ≤ N) (hb : β ≤ 1) (hx : p ∈ v.ReadingDomain N J R ε b)
    (hz : z ∈ v.ReadingDomain N J R ε b)
    (hs : v.SameCoupling N J R ε (Real.exp (-(2*(1/400))*N)))
    (hw : Secant.weight N (clock z-clock p) (kinetic z-kinetic p) = 0) :
    v.secantError N p z b ≤ Real.exp (-(1/400)*N) := by
  have hn' : 0 < N := by linarith only [hn]
  unfold Secant.weight at hw
  obtain ⟨hy,hG⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (mul_nonneg hn'.le
    (norm_nonneg _))).mp hw
  have he := sub_eq_zero.mp (abs_eq_zero.mp hy)
  have he' := sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hG).resolve_left hn'.ne'))
  have ha (x : State) (h : Trajectory.Body.Safe β J L x) :
      Chord.atMass x x (0,0) = (0,x.2) :=
    Chord.curve_left (lt_of_lt_of_le (by have := v.pos; positivity)
      (clock_range hb v.pos h.clock).1) (Chord.safe_positive h)
  have hh : z.2 = p.2 := by
    have hu := ha z hz.1
    have ht := ha p hx.1
    simp only [Chord.atMass,Chord.clockAt,Chord.mat,he,he'] at hu ht
    exact (Prod.mk.inj (hu.symm.trans ht)).2
  have hv := hs b z p hz hx hh
  simp only [normalizedReadout,Secant.normalize,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    ←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn'] at hv
  obtain ⟨hr,ht⟩ := max_le_iff.mp hv
  rw [secantError,he,he',sub_self,sub_self,sub_zero,sub_zero]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_inv_cancel_left₀ hn'.ne']
  have hu : Real.exp (-(2*(1/400))*N) ≤ Real.exp (-(1/400)*N) :=
    Real.exp_le_exp.mpr (by linarith only [hn'])
  linarith only [hr,ht,hu,mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(1/400)*N)).le]

theorem same_coupling_secant (hn : 2 ≤ N) (hb : β ≤ 1) (hx : p ∈ v.ReadingDomain N J R ε b)
    (hz : z ∈ v.ReadingDomain N J R ε b) (hs : v.SecantAt J R T N ε) (hh : z.2 = p.2) :
    v.secantError N p z b ≤ Real.exp (-(1/400)*N) := by
  refine coupling_error hn hb hx hz hs.1 ?_
  have he : kinetic z = kinetic p := congrArg Prod.snd hh
  have ht : clock z = clock p := by
    change 2*Real.pi^2/z.2.1^2 * root (kinetic z) = 2*Real.pi^2/p.2.1^2 * root (kinetic p)
    rw [he,hh]
  simp [Secant.weight,he,ht]

end Gauge
end Critical.Shield.Method.Vary
