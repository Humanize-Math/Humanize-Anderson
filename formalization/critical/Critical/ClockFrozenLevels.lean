import Critical.ClockFrozenMeter
import Critical.OrdinaryThirdBound

/-! Sharp estimates following a delay of half the physical logarithmic length. -/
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

namespace FrozenPrefix
open Alarm.Mass.Force.Mean PairPath

theorem third_payment {C D : ℝ} (hn : 1 ≤ N) (hd : 0 ≤ D) {u : ℝ} (hu : N/2 ≤ u) :
    C*tiny N^1024 + D*tiny N^1018 * Real.exp (-u) ≤ (C+2*D)/N^2 := by
  have hp := zero_lt_one.trans_le hn
  have ht := tiny_pos hp
  have ha : Real.exp (-u) ≤ 2*N⁻¹ := by
    rw [Real.exp_neg,← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) hp]
    linarith only [hu,Real.add_one_le_exp u]
  have hb : tiny N^1018 ≤ N⁻¹ := (pow_le_pow_of_le_one ht.le (tiny_small hn)
    (show 512 ≤ 1018 by decide)).trans_eq (tiny_512 hp)
  have he : tiny N^1024 = N⁻¹^2 := by rw [← tiny_512 hp,← pow_mul]
  rw [he]
  refine (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hb hd) ha
    (Real.exp_pos _).le (show 0 ≤ D*N⁻¹ by positivity))).trans_eq ?_
  ring

theorem scalar_payment {C K η : ℝ} (hn : 1 ≤ N) (hk : 0 ≤ K) (he : 0 ≤ η)
    {p : ℝ} (hp : p ≤ K/N * (Real.exp (-t/2)+N⁻¹)) (ht : 0 ≤ t) :
    2*(1088*η*Character.allowance*p + 2048*η*(C/N+(C/N)^2)) ≤
      (2*(2176*Character.allowance*K+2048*(C+C^2)))*η/N := by
  have hm := zero_lt_one.trans_le hn
  have hu : p ≤ K/N*2 := hp.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.exp_le_one_iff.mpr (by linarith only [ht] : -t/2 ≤ 0),
      inv_le_one_of_one_le₀ hn]) (by positivity))
  have hC : (C/N)^2 ≤ C^2/N := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hm (by nlinarith only [hn])
  have ha : 0 ≤ Character.allowance := by linarith only [Character.allowance_lo]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 1088*η*Character.allowance by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hC) (show 0 ≤ 2048*η by positivity)))
    zero_le_two).trans_eq ?_
  ring

theorem slopes (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        N/2 ≤ t-r.logRadius 0 →
        ∀ {G U : KineticMatrix} {η : ℝ}, matrixCube G (1/32) → (∀ i l, G i l = G l i) →
          (∀ i l, |U i l| ≤ η) → (∀ i l, U i l = U l i) →
          |Frozen.varianceDot μ₀ (r.field j t) G U t| ≤ K*η/N^2 ∧
          ∀ i l, |Frozen.matrixDot μ₀ (r.field j t) G U t i l| ≤ K*η/N := by
  obtain ⟨A,hA,h₁⟩ := Ordinary.first_full (scope:=scope) h hb d
  obtain ⟨H,hH,h₂⟩ := Ordinary.second_projected (scope:=scope) h hb d
  obtain ⟨C,D,hC,hD,h₃⟩ := Ordinary.third_bound (scope:=scope) h hb d
  let K := max (2176*(C+2*D)) (2*(2176*Character.allowance*H+2048*(A+A^2)))
  have hk : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨K,hk,?_⟩
  filter_upwards [h₁,h₂,h₃,balance_clock (scope:=scope) (q:=q) (m:=m) (W:=W)
    (φ:=φ) (L:=L+1) (B:=B) q.setup.beta,eventually_ge_atTop (256:ℝ)] with N h₁ h₂ h₃ hw hn
  intro b ha hv r j hj t ht hd G U η hG hg hU hu
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have he := (abs_nonneg _).trans (hU 0 0)
  have hjac : 1/2 ≤ Real.sqrt G.det := by
    linarith only [abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)]
  have ho := hv.1.origin
  obtain ⟨h₄,ht'⟩ := (hw b ha ho r).2 j hj t ht
  have hR : TwoLoop.Quadrature.Rule G (radiusTime t) N⁻¹ :=
    ⟨by linarith only [hjac],hG,hg,Mass.pos t,inv_pos.mpr hp,
     by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hn]),h₄⟩
  have hi := r.inputs ho hj ht
  have hs := r.stationary ho d.moving hj ht
  constructor
  · have hl := retained_arc r hj ht
    have hu := h₃ b ha hv r j (hj.trans r.prior) t hl (Ordinary.face_le_cut hj ht)
    have hf : (full b).field j t = r.field j t :=
      (track_field (full b) ho (hj.trans r.prior) hl).symm.trans (retained_field ho r hj ht)
    have heq : (full b).logRadius 0 = r.logRadius 0 := by rw [r.log_first,Track.logRadius,b.p.r.start]
    rw [hf,heq] at hu
    refine (Frozen.variance_bound hi hs hR hjac hU).trans ?_
    refine (mul_le_mul_of_nonneg_left (hu.trans (third_payment hn' hD hd))
      (show 0 ≤ 2176*η by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 2176*(C+2*D) ≤ K from le_max_left _ _) he) (sq_nonneg _))
  · intro i l
    have hm : radiusTime t ≤ 1/256 := ht'.trans
      (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn)
    refine (Frozen.matrix_bound hi hs hR hjac hU hu hm (h₁ b ha hv r j hj t ht) i l).trans ?_
    exact (scalar_payment hn' hH he (h₂ b ha hv r j hj t ht)
      ((half_pos hp).le.trans hd)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) he) hp.le)

end FrozenPrefix
end Critical.Shield.Method
