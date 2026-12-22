import PaperAlignment.PowerMarkedBuffer
import PaperAlignment.PowerMarkedPhysical
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open private jump_gain from Critical.AnnulusFreeCrudeGood

theorem joint_marked_full {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {t : ℝ} (y : s.Shot t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 →
      Through (s.sample x) P (-β*A) (2*R) →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
          h.GlobalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) ∧
          h.LocalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (marked_samples g hB family hT hh hδ hβ)] with R hj
  filter_upwards [ht.eventually hj] with J hdata
  intro δ hd
  let θ := min δ 1
  have hθ : 0 < θ := lt_min hd zero_lt_one
  obtain ⟨C,c,hC,hc,h₀⟩ := hdata hθ (min_le_right _ _)
  have hk : 0 < c/8 := by positivity
  refine ⟨c/8,hk,?_⟩
  have hw : Tendsto (fun N => gradientSize N θ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < θ/8/512 by positivity)
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (h₀.and
    (hw.eventually (gradient_allowance_wide q.setup hk C (radiusFactor16 φ B))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(c/8))))] with N hn hn' hN hex
  intro A ha ha' s x h t y hy hP hg hrun k
  obtain ⟨ht',hcol⟩ := hT' A (hn.trans ha)
  have hG : 0 ≤ gradientSize A θ := by
    have := s.pos
    unfold gradientSize Tangent.FreeSum.localCap
    positivity
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  obtain ⟨E,hE,hμ,hz⟩ := ht' h y.bound y.arc hy rfl hx hrun
  refine ⟨E,hE,hμ,?_⟩
  intro n hn₀
  letI : NeZero n := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hn₀)⟩
  have hb : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans ha)
  obtain ⟨hu₀,hu₁,hu₂,_⟩ := h.pulse_scale y.bound y.arc hy rfl hb
  have hr := Real.exp_pos t
  have hs := hu₂.trans (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2))
  filter_upwards [hz n hn₀,ae_restrict_mem (h.safe_meas y.bound),ae_restrict_of_ae
    (h.local_marked n y.bound),ae_restrict_of_ae (h.global_marked n y.bound)] with z hz' hsafe hjump hall he
  have hd₀ : 0 ≤ radiusFactor16 φ B := zero_le_one.trans (le_max_left _ _)
  obtain ⟨hcharge⟩ := (hz' he).wide_charges h y.bound hr hu₀ hu₁ hs
    (h.first_radius16 hB y.arc) hc hg.le hC hG hd₀ hcol
  have hgain := jump_gain hd hθ (min_le_left _ _) hN ha ha' hg.le hex
  have hnn := mul_nonneg hg.le (pow_nonneg hG 3)
  exact ⟨hall hsafe _ hk hr hu₁ hnn
    ((le_mul_of_one_le_left hnn (Real.one_le_exp_iff.mpr (by positivity))).trans hgain) hcharge,
    (hjump hsafe _ hk hr hu₁ hnn hcharge).mono hgain⟩


open Local FreeSum Even Metric
theorem T_grad_marked_full_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0), ∀ {t : ℝ} (y : s.Shot t), t ≤ -β*A →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂ν₀, z ∉ E →
          h.GlobalMarked n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) ∧
          h.MarkedExterior n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) := by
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
  refine ⟨q,m,hw q m hcal.step,?_⟩
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [joint_marked_full hg' hb b hT hh hδ p.tiny,ht.eventually hs] with R hr hr'
  filter_upwards [hr,ht.eventually hr'] with J hj hj'
  intro χ hχ
  obtain ⟨κ,hκ,hh'⟩ := hj hχ
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hh',hj',eventually_ge_atTop ((1024/β)^2)] with A ha ha' hlarge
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
  have hend : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hl := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hend
  have hk : k ≤ s.grid.firstFace (-β*A) := s.grid.first_le (hy.trans
    (s.grid.first_spec hl hend.ge).2.2)
  have hsafe := ha' h hx hf k hk
  refine ⟨E ∪ (h.safe k)ᶜ,hE.union (h.safe_meas y.bound).compl,?_,?_⟩
  · have h₁ : (ν₀).real E ≤ Real.exp (-(Q+2)*A) :=
      hprob.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.1 s.pos.le]))
    have h₂ : (ν₀).real (h.safe k)ᶜ ≤ Real.exp (-(Q+2)*A) :=
      hsafe.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.2 s.pos.le]))
    refine (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← two_mul,show -Q*A = 2*A + -(Q+2)*A by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (2*A),s.large])
      (Real.exp_pos _).le
  intro n hn
  filter_upwards [(ae_restrict_iff' (h.safe_meas y.bound)).mp (hgood n hn)] with z hz hz'
  have safe : z ∈ h.safe k := by
    by_contra hn
    exact hz' (Or.inr hn)
  obtain ⟨h₁,h₂⟩ := hz safe (fun h => hz' (Or.inl h))
  have hu : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le))
  have hp := s.pos
  exact ⟨h₁,h₂.exterior (Real.exp_pos t) hu hκ (by positivity)⟩

theorem T_grad_marked_full (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ l : ℕ, (l:ℝ) ≤ Real.exp A →
      ∀ (t : Fin l → ℝ) (y : ∀ i, s.Shot (t i)),
        (∀ i, t i ≤ -β*A) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        ∀ z ∉ E, ∀ i, h.HilbertMarked (s.grid.firstFace (t i)) z
          (h.contact (y i).bound (y i).arc) κ (Real.exp (t i)) (x.2.1*A^χ) := by
  filter_upwards [T_grad_marked_full_one W φ (Q+1)] with β hβ
  filter_upwards [hβ] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ
  obtain ⟨κ,hκ,ha⟩ := hJ χ hχ
  refine ⟨κ,hκ,?_⟩
  filter_upwards [ha] with A hA
  intro s x hx hf
  obtain ⟨h,hh⟩ := hA s x hx hf
  refine ⟨h,?_⟩
  intro l hl t y ht
  choose E he hp hg using fun i => hh (y i) (ht i)
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  let good := fun (z : ℕ → Ω) (i : Fin l) => h.HilbertMarked (s.grid.firstFace (t i)) z
    (h.contact (y i).bound (y i).arc) κ (Real.exp (t i)) (x.2.1*A^χ)
  let F := {z | ¬ (∀ i, z ∉ E i → good z i)}
  have hF : (ν₀) F = 0 := by
    refine ae_iff.mp (ae_all_iff.mpr ?_ : ∀ᵐ z ∂ν₀, ∀ i, z ∉ E i → good z i)
    intro i
    filter_upwards [hg i _ (Nat.lt_succ_self _)] with z hz hz'
    exact h.hilbert_marked (y i).bound (Nat.lt_succ_self _) (by have := s.pos; positivity)
      (hz hz').1 (hz hz').2
  let G := toMeasurable ν₀ F
  have hG : (ν₀).real G = 0 := by simp only [Measure.real,G,measure_toMeasurable,hF,ENNReal.toReal_zero]
  refine ⟨G ∪ ⋃ i, E i,(measurableSet_toMeasurable _ _).union (MeasurableSet.iUnion he),?_,?_⟩
  · have hs := measureReal_union_le (μ:=ν₀) G (⋃ i, E i)
    rw [hG,zero_add] at hs
    refine hs.trans ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hp i)).trans ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  intro z hz i
  have hz' : z ∉ F := fun hf => hz (.inl (subset_toMeasurable _ _ hf))
  exact (not_not.mp hz') i (fun he => hz (.inr (mem_iUnion.mpr ⟨i,he⟩)))


end Room
end Gauge
end Critical.Shield.Method.Vary

