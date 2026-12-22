import Critical.ClockLinearSmall

/-! The two nonlinear cubic sources needed for the first linear pass. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix


structure JointTerms (r : b.Retained) (G : KineticMatrix) (j : ℕ) (t A H : ℝ) : Prop where
  three : PairSize G t (triangleError r G j t) A
  two : ThirdSize G t (binaryError r G j t) H
  four : ThirdSize G t (boxError r G j t) H

def JointSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧ 2*δ*Real.log N ≤ p.ω*(p.l-r.logRadius 0) ∧
  ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
    JointTerms r G j t (pairPrice N C p.ω p.l p.u t) (thirdPrice N C p.ω p.l p.u t)

theorem PeelControl.linear_coarse (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        capAmount rates φ β J ≤ C/2*p.ω → p.ω ≤ 1 → matrixCube G (1/32) →
        JointSources p → ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
          Coefficient.Coarse r G j t (tiny N) (thirdPrice N C p.ω p.l p.u t) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.linear_small (scope:=scope) hb d)
  obtain ⟨A,hA,hk⟩ := h.kinetic_speed (scope:=scope) hb d
  have hc := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [hk,h.variance_speed (scope:=scope) hb d,threshold_eventually hA,hc,
    eventually_ge_atTop X,tiny_margins 1000000000000,h.profile_uniform (scope:=scope) hb d,
    eventually_ge_atTop (1:ℝ)] with N h₁ h₂ h₃ hc hX' hs₀ hprofile hN
  intro b hl hv C D K δ G r p hcap hω hG hf
  have hn := zero_lt_one.trans_le hN
  have hw : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  have he : r.logRadius 0 ≤ p.l := by
    have hu := mul_nonneg (mul_nonneg zero_le_two p.power.le) (Real.log_nonneg hN)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hu.trans hf.2.1) p.rate)
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  intro j hj t ht hu
  have hx := Ioo_subset_Icc_self ht
  obtain ⟨ha,hb⟩ := h₃ (r.logRadius 0) t
  obtain ⟨_,hh⟩ := h₁ b hl hv r j hj t hx
  have hd i l := (hh i l).trans ha
  have hz : |flux r j t/Real.sqrt G.det| ≤ threshold N (r.logRadius 0) t := by
    rw [abs_div,abs_of_pos p.jacobian]
    refine le_trans ?_ hb
    rw [div_le_iff₀ p.jacobian]
    exact (h₂ b hl hv r j hj t hx).trans
      ((show tiny N^750 = 2*tiny N^750*(1/2) by ring).le.trans
        (mul_le_mul_of_nonneg_left hjac (mul_nonneg zero_le_two (pow_nonneg (tiny_pos hn).le _))))
  have h₀ := (abs_nonneg _).trans hz
  have h₅ := moving_third p.cube h₀ hd hz
  have hq := (margin (u:=p.u) hn hc p.unit p.rate hω hw he ((r.before hj).trans hx.1)).2
  obtain ⟨_,h₂,h₄⟩ := hf.2.2 _ hj t ht hu
  have hs := hX _ (hX'.trans hl) b rfl hv r j hj t ht p.cube hjac
  have hm (n : ℕ) : tiny b.p.i.length^n ≤ tiny N^n := pow_le_pow_left₀ hs.positive.le
    (Real.rpow_le_rpow_of_nonpos hn hl (by norm_num)) _
  have hs' : Coefficient.Small r G j t (tiny N) := ⟨p.cube,tiny_pos hn,
    by linarith only [hs₀], hs.b.trans (hm _),fun i l => (hs.shift i l).trans (hm _),
    fun k => (hs.edge k).trans (hm _),hs.loop.trans (hm _)⟩
  have ho := hv.1.origin
  obtain ⟨Q,hQ,hk,hQ'⟩ := ho.reference j
  have hvalid : Valid r j := by
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk,matrixKinetic_eq_heat]
    have hm := ho.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos ho.start.hl ho.start.hb b.p.i).le
    exact ⟨ho.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm ho hj hs⟩
  have hp : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity)
    (hprofile b hl hv r j hj t hx).1
  exact ⟨hs',h₂,h₄,fun k => (h₅ k).trans hq,
    third_split (r.inputs ho hj hx) (r.stationary ho d.moving hj hx) hvalid ht hp
      (real_field ho hj hx) G⟩

end Critical.Shield.Method
