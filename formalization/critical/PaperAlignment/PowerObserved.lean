import PaperAlignment.PowerGradientCost
import PaperAlignment.PowerGradient
import PaperAlignment.PowerExterior
import Critical.ScoreHeatAligned
import Critical.TangentDuoSafe
import Critical.FastGauge
import FixedMass.Talenti

/-! Physical pulse gradients on the incoming face of the recorded mesh.
Both estimates hold on the full sample space with one exceptional set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance observedGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

def ExteriorJump (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (M : ℝ) (u : Directions n), (∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) →
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖))

theorem T_grad_incoming (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q : ℝ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0), ∀ {t : ℝ} (y : s.Shot t), t ≤ -β*A →
      Real.exp (-A) * φ.radius ≤ Real.exp t →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂ν₀, z ∉ E →
          h.GlobalJump n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) ∧
          h.ExteriorJump n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*A^χ) := by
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
  filter_upwards [joint_gradient hg' hb b hT hh hδ p.tiny,ht.eventually hs] with R hr hr'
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
  intro t y hy hε k
  have hP : (-A,x,0) ∈ Plate β J A := by
    change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have hg₀ : 0 < x.2.1 := pos_of_mul_pos_left (Real.pi_pos.trans_le hx.strength.1)
    (Real.sqrt_nonneg _)
  have hε' : h.data.i.ε * φ.radius ≤ Real.exp t := by
    have hr : h.data.i.ε = Real.exp (-A) := by
      simpa only [neg_neg] using record_scale h.pos x
    rw [hr]
    exact hε
  obtain ⟨E,hE,hprob,hgood⟩ := ha le_rfl (by linarith only [s.pos]) h y hy hP hg₀ hf hε'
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

end Room
end Gauge
end Critical.Shield.Method.Vary

