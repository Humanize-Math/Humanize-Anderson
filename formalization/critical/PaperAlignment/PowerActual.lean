import PaperAlignment.PowerMoments
import Critical.AnnulusPowerSupply
import Critical.AnnulusPowerBase
import Critical.FastGauge
import Critical.ScorePlan
import FixedMass.Talenti

/-! The physical resolvent on any prescribed finite list of at most
exp(A) faces. One event controls every center, input and power from 2 to 16. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

theorem T_Lp_toSixteen (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000)
    (Q : ℝ) (c D : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ χ : ℝ, 0 < χ → ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        ∀ n : ℕ, (n:ℝ) ≤ Real.exp A →
        ∀ (j : Fin n → ℕ) (t : Fin n → ℝ) (hj : ∀ l, j l ≤ s.grid.k)
          (ht : ∀ l, t l ∈ s.grid.arc (j l)), (∀ l, t l ≤ -β*A) →
        ∃ E, MeasurableSet E ∧ (Seed.product P : Measure (ℕ → Ω)).real E ≤ Real.exp (-Q*A) ∧
          ∀ z ∉ E, ∀ l, ∀ y : UnitTorus, ∀ f : UnitTorusL2,
            PhysicalInput c D (Real.exp (t l)) y f →
            ∀ p : ℕ, 2 ≤ p → p ≤ 16 →
            MassPower ((h.contact (hj l) (ht l)).G z f) p (C*Real.exp (t l)^4*A^χ) := by
  let d : Spatial.Deep.Depth := ⟨max 1 Q,le_max_left _ _⟩
  have hd := Spatial.Deep.depth_pos (Spatial.Deep.bump d)
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨C,hC,henv⟩ := input_envelope hc D
  refine ⟨(C/β)^2+1,by positivity,?_⟩
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  filter_upwards [Gauge.exists_large (β:=β) W φ,Alarm.OffBall.clipping W φ
    (by positivity : 0 ≤ 64*(Spatial.Deep.bump d).val),eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨q,m,hs,hδ,⟨b⟩,hh,_,_,_⟩ := make B hb
  refine ⟨q,m,hg q m hs,?_⟩
  have hpw := (power_inputs W φ m hb b (ζ₀:=d) hp hT hh hδ hu).2
  obtain ⟨l,hsc,hin⟩ := (hpw.and
    (all_inward W φ m 2 (by norm_num) b hh hb hδ hu hT)).exists
  filter_upwards [hin] with R hr
  filter_upwards [hr] with J hJ
  intro χ hχ
  filter_upwards [hJ,base_arc16 (hsc J) hχ hC,eventually_ge_atTop ((1024/β)^2)]
    with A ha hbase hlarge
  intro s x hx hf
  have hm : ‖kinetic x‖ ≤ β/1024 := by
    refine hx.small.trans ?_
    have he := (Real.le_sqrt (by positivity : 0 ≤ 1024/β) s.pos.le).mpr hlarge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr s.pos),div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    linarith only [(div_le_iff₀ hβ).mp he]
  let h := s.room_end hx.toInside hm
  refine ⟨h,?_⟩
  intro n hn j t hj ht htop
  have hv := s.valid hx
  have hw (i : Fin n) :=
    hbase h (hj i) (ht i) (htop i) hv (ha _ (s.at_length x) hv) hf
  choose E he hE hgood using hw
  refine ⟨⋃ i, E i,MeasurableSet.iUnion he,?_,?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun i _ => hE i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    have hq : Q ≤ d.val := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right hq s.pos.le,
      mul_le_mul_of_nonneg_right d.property s.pos.le,s.pos]
  intro z hz i y f hu'
  have he' := hgood i z (fun h => hz (mem_iUnion.mpr ⟨i,h⟩))
  exact contact_output (a:=h.contact (hj i) (ht i)) (h.true_arc_time (hj i) (ht i))
    (Real.one_le_rpow (by linarith only [s.large]) hχ.le) he'
    (henv (Real.exp_pos _) hu').1

end Critical.Shield.Method.Vary.Gauge.Room

