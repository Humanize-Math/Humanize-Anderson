import PaperAlignment.PowerLp
import PaperAlignment.PowerSigmaRawFinal
import PaperAlignment.PowerSigmaNoisePoint
import PaperAlignment.PowerSigmaStatement

/-! Proposition T:Lp. One event handles each prescribed list, every center and every input,
for all integer powers from 2 through a freely chosen finite ceiling. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaListPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

theorem T_Lp_lists (maxOrder : ℕ) (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    (Q growth : ℝ) (c D : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ → ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ (I : Type) [Fintype I], (Fintype.card I:ℝ) ≤ Real.exp (growth*A) →
        ∀ (j : I → ℕ) (t : I → ℝ) (hj : ∀ l, j l ≤ s.grid.k)
          (ht : ∀ l, t l ∈ s.grid.arc (j l)), (∀ l, t l ≤ -β*A) →
        ∃ E, MeasurableSet E ∧ (Seed.product P : Measure (ℕ → Ω)).real E ≤ Real.exp (-Q*A) ∧
          ∀ z ∉ E, ∀ l, ∀ y : UnitTorus, ∀ f : UnitTorusL2,
            PhysicalInput c D (Real.exp (t l)) y f →
            ∀ p : ℕ, 2 ≤ p → p ≤ maxOrder →
            MassPower ((h.contact (hj l) (ht l)).G z f) p (C*Real.exp (t l)^4*A^χ) := by
  let d : Spatial.Deep.Depth := ⟨max 1 (Q+growth),le_max_left _ _⟩
  have hd := Spatial.Deep.depth_pos (Spatial.Deep.bump d)
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨C,hC,henv⟩ := input_envelope hc D
  refine ⟨(C/β)^2+1,by positivity,?_⟩
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ
    (by positivity : 0 ≤ 64*(Spatial.Deep.bump d).val),eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have hpw := power_ready_even maxOrder W φ m hb b (ζ₀:=d) hp hT hh hδ hu
  obtain ⟨l,hsc,hin⟩ := (hpw.and
    (all_inward W φ m 2 (by norm_num) b hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro χ hχ
  filter_upwards [hJ,base_arc_even maxOrder (hsc J) hχ hC,eventually_ge_atTop ((1024/β)^2)]
    with A ha hbase hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro I hI hn j t hj ht htop
  have hv := s.valid hx
  have hw (i : I) :=
    hbase h (hj i) (ht i) (htop i) hv (ha _ (s.at_length x) hv) hf
  choose E he hE hgood using hw
  refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_,?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hE i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hq : Q+growth ≤ d.val := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hq s.pos.le,
      mul_le_mul_of_nonneg_right d.property s.pos.le,s.pos]
  intro z hz i y f hu'
  have he' := hgood i z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
  intro p hl hu
  exact contact_output_even maxOrder (a:=h.contact (hj i) (ht i)) (h.true_arc_time (hj i) (ht i))
    (Real.one_le_rpow (by linarith only [s.large]) hχ.le) he'
    (henv (Real.exp_pos _) hu').1 p hl (hu.trans (by unfold Quartic.Moment.order;omega))

end Critical.Shield.Method.Vary.Gauge.Room

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sigmaRawListFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus

/-- Uniform physical gradient, exterior tail, and full two-sample
comparison including the feedback of all earlier amplitudes. Both sides
of interior insertions and the terminal incoming face are permitted. -/
theorem T_grad_sigma_raw_lists (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (Q growth K₀ : ℝ) (hK : 0 ≤ K₀) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ →
      ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < C ∧ ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A) (x : State),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∃ h : s.Room (-A,x,0),
      ∀ (I : Type) [Fintype I], (Fintype.card I:ℝ) ≤ Real.exp (growth*A) →
      ∀ (t : I → ℝ) (y : ∀ i, MarkSite s (t i)),
        (∀ i, t i ≤ -β*A) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-Q*A) ∧
        (∀ z ∉ E, ∀ i, h.FaceGradientRatio (y i) z κ (x.2.1*A^χ)) ∧
        ∀ z ∉ E, ∀ z' ∉ E, ∀ i, h.ComparedRaw (y i) z z' δ K₀ χ C := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  filter_upwards [T_grad_sigma_raw σ₀ hσ hlim W φ (Q+growth) K₀ hK] with β hβ
  filter_upwards [hβ] with B hb
  obtain ⟨q,m,hg,hr⟩ := hb
  refine ⟨q,m,hg,?_⟩
  filter_upwards [hr] with R hR
  filter_upwards [hR] with J hJ
  intro χ hχ
  obtain ⟨κ,δ,C,hκ,hδ,hC,ha⟩ := hJ χ hχ
  refine ⟨κ,δ,C,hκ,hδ,hC,?_⟩
  filter_upwards [ha] with A hA
  intro s x hx hf
  obtain ⟨h,hh⟩ := hA s x hx hf
  refine ⟨h,?_⟩
  intro I hI hl t y hmax
  have hone : ((1:ℕ):ℝ) ≤ Real.exp A := by
    simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr s.pos.le
  choose E hE he hpoint hpair using fun i : I => hh 1 hone (fun _ => t i)
    (fun _ => y i) (fun _ => hmax i)
  refine ⟨⋃ i, E i,MeasurableSet.iUnion hE,?_,?_,?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => he i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  · exact fun z hz i => hpoint i z (fun h => hz (Set.mem_iUnion.mpr ⟨i,h⟩)) 0
  exact fun z hz z' hz' i => hpair i z (fun h => hz (Set.mem_iUnion.mpr ⟨i,h⟩))
    z' (fun h => hz' (Set.mem_iUnion.mpr ⟨i,h⟩)) 0

end Room
end Gauge
end Critical.Shield.Method.Vary
end

