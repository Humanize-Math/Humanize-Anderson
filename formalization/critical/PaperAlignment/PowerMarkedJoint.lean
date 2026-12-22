import PaperAlignment.PowerMarkedAgreement
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel



variable {h}
open Local FreeSum Even Metric
theorem T_grad_joint_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ γ b C θ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ hb : 0 < b, ∀ᶠ A in atTop,
      8*twinUnit hb C ((gradientSize A θ)^4) ≤ A^χ ∧
      ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0), ∀ {t : ℝ} (y : MarkSite s t), t ≤ -β*A →
      let k := y.k
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂ν₀, z ∉ E →
          h.GlobalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) ∧
          h.MarkedExterior n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) ∧
          h.SeedSample y z b (gradientSize A θ) C γ := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [large_history Q,Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β hex p
  have hβ := p.positive
  filter_upwards [p.sensorSetup φ W,Gauge.exists_large (β:=β) W φ,eventually_gt_atTop (0:ℝ)]
    with B hg hw hb
  obtain ⟨d⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hcal,_⟩ := (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb d).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B d i
  let K := p.weightBound φ
  have hh : 103 < m.H := by unfold m; rw [hcal.score]; norm_num
  have hδ : q.δ ≤ β := hcal.gap.le
  obtain ⟨b⟩ := hcal.family
  have hg' := hg d i
  have hY : 0 ≤ crudePrice m := (by positivity : 0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have he := probability_exponents m K (hex q m hδ)
  have hs := terminal_safe hY b hh hb hδ p.tiny hT hg'.half hcal.screens
  let ζ₀ := plateDepth (frozenExponent q m.H K)
  obtain ⟨_,hpow⟩ := Room.power_inputs (ζ₀:=ζ₀) W φ m hb b hg'.spatial_plus hT hh hδ p.tiny
  obtain ⟨l₀,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) b hh hb hδ p.tiny hT)).exists
  obtain ⟨C,γ,hC,hγ,hwin⟩ := marked_window W φ m B b.profiles
  obtain ⟨b₀,hb₀,hmark⟩ := marked_eighth (Ω:=Ω) q
  have hb₁ : 0 < 4*b₀ := by positivity
  refine ⟨q,m,hw q m hcal.step,?_⟩
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [joint_marked_face hg' hb b hT hh hδ p.tiny,ht.eventually hs,ht.eventually hin] with R hr hr' hr₁
  filter_upwards [hr,ht.eventually hr',ht.eventually hr₁] with J hj hj' hj₁
  intro χ hχ
  obtain ⟨κ,hκ,hh'⟩ := hj hχ
  let θ := min χ 1
  have hθ : 0 < θ := lt_min hχ zero_lt_one
  refine ⟨κ,γ,4*b₀,C,θ,hκ,hγ,hb₁,?_⟩
  filter_upwards [hh',hj',eventually_ge_atTop ((1024/β)^2),hwin,hj₁,
    hmark hθ (min_le_right _ _),seed_price hθ (min_le_left _ _) hb₁ C,
    base_arc16 (hsc (2*J)) (inputPower_pos hθ 0) (show 0 < heatConst+1
      by linarith only [heat_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A ha ha' hlarge hw hv hh₀ hprice hbase hπ
  refine ⟨hprice,?_⟩
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro t y hy k
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  obtain ⟨E,hE,hprob,hgood⟩ := ha le_rfl (by linarith only [s.pos]) h y hy hP hg₀ hf
  have hk : k ≤ s.grid.firstFace (-β*A) := mark_before y.before
  have hsafe := ha' h hx hf k hk
  have hv₀ := s.valid hx
  obtain ⟨G,hG,hg,hg'⟩ := hbase h y.bound y.arc hy hv₀ (hv _ (s.at_length x) hv₀) hf
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨Real.exp_le_one_iff.mpr (hy.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le)),?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ hβ).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  refine ⟨(E ∪ G) ∪ (h.safe k)ᶜ,(hE.union hG).union (h.safe_meas y.bound).compl,?_,?_⟩
  · have h₁ : (ν₀).real E ≤ Real.exp (-(Q+2)*A) :=
      hprob.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.1 s.pos.le]))
    have h₂ : (ν₀).real (h.safe k)ᶜ ≤ Real.exp (-(Q+2)*A) :=
      hsafe.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.2 s.pos.le]))
    have h₃ : (ν₀).real G ≤ Real.exp (-(Q+2)*A) := by
      have hh : 256*(frozenExponent q m.H K+12) ≤ ζ₀.val := le_max_right _ _
      have hn := Spatial.Deep.depth_pos ζ₀
      refine hg.trans (Real.exp_le_exp.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_right he.1 s.pos.le,
        mul_le_mul_of_nonneg_right hh s.pos.le,mul_nonneg hn.le s.pos.le,s.pos]
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₃)) h₂).trans ?_)
    rw [show ∀ x : ℝ, x + x + x = 3*x by intro x;ring,
      show -Q*A = 2*A + -(Q+2)*A by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (2*A),s.large])
      (Real.exp_pos _).le
  intro n hn
  filter_upwards [(ae_restrict_iff' (h.safe_meas y.bound)).mp (hgood n hn),h.seed_jump_zero] with z hz hd hz'
  have safe : z ∈ h.safe k := by
    by_contra hn
    exact hz' (Or.inr hn)
  obtain ⟨h₁,h₂⟩ := hz safe (fun h => hz' (.inl (.inl h)))
  have hu : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le))
  have hp := s.pos
  have hdry : h.Dry z := (h.frozenSafe_good (k:=k) (z:=z)
    (by rwa [h.frozenSafe_eq y.bound])).1
  refine ⟨h₁,h₂.exterior (Real.exp_pos t) hu hκ (by positivity),hu,
    hh₀ h y.bound y.arc hs₀ le_rfl z (hg' z (fun he => hz' (.inl (.inr he)))),hd hdry _,?_⟩
  intro p M hm hw' z' hs
  refine ⟨hw h y hs₀ hm (by rw [dist_self]; positivity) hs,?_⟩
  exact hw h y hs₀ hm (by rw [dist_comm]; exact hw') hs


end Room
end Gauge
end Critical.Shield.Method.Vary

