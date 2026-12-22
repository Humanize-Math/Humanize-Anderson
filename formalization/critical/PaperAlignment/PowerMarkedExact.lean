import PaperAlignment.PowerMarkedRecords
import PaperAlignment.PowerMarkedApply
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem T_grad_complete_one (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q K₀ : ℝ) (hK : 0 ≤ K₀) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0), ∀ {t : ℝ} (y : MarkSite s t), t ≤ -β*A →
      ∃ (E : Set (ℕ → Ω)) (Good : (ℕ → Ω) → Prop),
        MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        (∀ᵐ z ∂ν₀, z ∉ E → Good z) ∧
        (∀ z, Good z → h.FaceGradient y z κ (x.2.1*A^χ)) ∧
        ∀ z z', Good z → Good z' → h.ComparedAt y z z' δ K₀ χ := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [large_history Q,large_history (6*(K₀+2)),Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β hex hlarge₀ p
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
  obtain ⟨ρ,hρ,hcomp⟩ := comparison_rates W φ m B b K K₀ hK
  let ξ := max 0 (historyExponent m+22)
  have hξ : 22 ≤ ξ := (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  have hξ' : 6*(K₀+2) ≤ ξ-21 := by
    have hh : historyExponent m+22 ≤ ξ := le_max_right _ _
    linarith only [hh,hlarge₀ q m hδ]
  refine ⟨q,m,hw q m hcal.step,?_⟩
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [joint_marked_face hg' hb b hT hh hδ p.tiny,ht.eventually hs,
    ht.eventually (marked_records hg' hb b hT hh hδ p.tiny)] with R hr hr' hr₁
  filter_upwards [hr,ht.eventually hr',ht.eventually hr₁] with J hj hj' hj₁
  intro χ hχ
  obtain ⟨κ,hκ,hh'⟩ := hj hχ
  let θ := min χ 1 / 64
  have hθ : 0 < θ := by unfold θ; positivity
  have hu : θ ≤ 1/64 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hχ' : 16*θ ≤ χ := by unfold θ; linarith only [hχ,min_le_left χ 1]
  obtain ⟨n,γ,c,C,δ,hγ,hc,hC,hδ₁,hδ₂,hm,hκ',hrec⟩ := hj₁ hθ (by linarith only [hu]) hρ
  have hrates := hcomp n hγ hc hC hξ hξ' hδ₁ hδ₂ hm hκ' hθ hu hχ'
  refine ⟨κ,δ,hκ,hδ₁,?_⟩
  filter_upwards [hh',hj',eventually_ge_atTop ((1024/β)^2),hrates,hrec]
    with A ha ha' hlarge hcompare hrecords
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro t y hy
  let k := y.k
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  obtain ⟨E,hE,hprob,hgood⟩ := ha le_rfl (by linarith only [s.pos]) h y hy hP hg₀ hf
  have hk : k ≤ s.grid.firstFace (-β*A) := mark_before y.before
  have hsafe := ha' h hx hf k hk
  obtain ⟨G,hG,hg,hg'⟩ := hrecords h y hy hx hf
  let Good := fun z => h.FaceGradient y z κ (x.2.1*A^χ) ∧ h.MatchedSample y n z K γ c C ξ δ (A^θ)
  refine ⟨(E ∪ G) ∪ (h.safe k)ᶜ,Good,(hE.union hG).union (h.safe_meas y.bound).compl,
    ?_,?_,fun z hz => hz.1,fun z z' hz hz' => hcompare h y hy hx hz.2 hz'.2⟩
  · have h₁ : (ν₀).real E ≤ Real.exp (-(Q+2)*A) :=
      hprob.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.1 s.pos.le]))
    have h₂ : (ν₀).real (h.safe k)ᶜ ≤ Real.exp (-(Q+2)*A) :=
      hsafe.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.2 s.pos.le]))
    have h₃ : (ν₀).real G ≤ Real.exp (-(Q+2)*A) :=
      hg.trans (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he.1 s.pos.le]))
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₃)) h₂).trans ?_)
    rw [show ∀ x : ℝ, x + x + x = 3*x by intro x;ring,
      show -Q*A = 2*A + -(Q+2)*A by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (2*A),s.large])
      (Real.exp_pos _).le
  filter_upwards [(ae_restrict_iff' (h.safe_meas y.bound)).mp (hgood _ (Nat.lt_succ_self _)),
    (ae_restrict_iff' (h.safe_meas y.bound)).mp hg',
    h.physical_line_derivative y.bound y.arc] with z hz hz₁ hd hz'
  have safe : z ∈ h.safe k := by
    by_contra hn
    exact hz' (Or.inr hn)
  obtain ⟨h₁,h₂⟩ := hz safe (fun h => hz' (.inl (.inl h)))
  refine ⟨?_,hz₁ safe (fun he => hz' (.inl (.inr he)))⟩
  have hu : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) s.pos.le))
  have hp := s.pos
  have hG : 0 ≤ x.2.1*A^χ := by positivity
  have hh := h.hilbert_marked y.bound (Nat.lt_succ_self _) hG h₁
    (h₂.exterior (Real.exp_pos t) hu hκ hG)
  intro p e he g₀
  refine ⟨(hd 0 p).1,?_,hh.response hG p e he⟩
  intro u
  dsimp only [g₀]
  rw [marked_pair]
  exact e.hasFDerivAt.comp_hasDerivAt 0 (hd u p).2

end Room
end Gauge
end Critical.Shield.Method.Vary

