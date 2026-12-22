import Critical.ClockTreePowers

/-! Temporal bounds for the differentiated tree error, including the initial layer. -/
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






namespace Angular
open Alarm.Mass.Force.Mean PairPath



theorem power_budget {f g h k ε z E : ℝ} (hz : 0 < z) (hu : z ≤ 1) (hE : 0 ≤ E)
    (hE' : E ≤ 1) (hf : f ≤ z^494) (hg : g ≤ z^494) (hh : h ≤ z^1006) (hk : k ≤ z^1262)
    (he : ε ≤ z^1016+z^511*E) (hg' : 0 ≤ g) (hh' : 0 ≤ h) (he' : 0 ≤ ε) :
    h+2*(f*g) ≤ 3*z^988 ∧ k+f*h + ε*(2*g+ε) ≤ 6*z^1262+4*z^1005*E := by
  have hp {m n : ℕ} (h : m ≤ n) : z^n ≤ z^m := pow_le_pow_of_le_one hz.le hu h
  have hfg := mul_le_mul hf hg hg' (by positivity)
  have hfh := mul_le_mul hf hh hh' (by positivity)
  rw [← pow_add] at hfg hfh
  change f*g ≤ z^988 at hfg
  change f*h ≤ z^1500 at hfh
  have hu' : 2*g+ε ≤ 4*z^494 := by
    linarith only [hg,he,hp (show 494 ≤ 1016 by decide),hp (show 494 ≤ 511 by decide),
      mul_le_of_le_one_right (show 0 ≤ z^511 by positivity) hE']
  have hprod := mul_le_mul he hu' (add_nonneg (mul_nonneg zero_le_two hg') he')
    (add_nonneg (pow_nonneg hz.le _) (mul_nonneg (pow_nonneg hz.le _) hE))
  rw [show (z^1016+z^511*E)*(4*z^494) = 4*z^1510 + 4*z^1005*E by
    rw [add_mul,mul_left_comm (z^1016),mul_right_comm (z^511),mul_left_comm (z^511),← pow_add,← pow_add]] at hprod
  constructor
  · linarith only [hh.trans (hp (show 988 ≤ 1006 by decide)),hfg]
  · linarith only [hk,hfh.trans (hp (show 1262 ≤ 1500 by decide)),hprod,
      hp (show 1262 ≤ 1510 by decide)]

open Tree

theorem velocity :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ {N t s : ℝ}
      {V T : Space Ω → UnitTorusOperator} {z : Record.Box},
      1 ≤ N → s ≤ t → Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 →
      Inputs V T (HeatVectors.a z) t → Mean.Preserves V → Stationary μ₀ V t → Powers μ₀ V N t s →
        PairPath.rawCost (n:=2) t (relativeSource μ₀ V T t coarseCovarianceOrder) ≤ C*tiny N^988 ∧
        Force.cost 0 t (PairPath.residual μ₀ V (HeatVectors.a z) t) ≤
          D*(6*tiny N^1262+4*tiny N^1005*Real.exp (-(t-s))) := by
  obtain ⟨A,hA,h₂⟩ := pair_source
  obtain ⟨B,hB,h₃⟩ := cube_source
  refine ⟨A*3,B,by positivity,hB,?_⟩
  intro N t s V T z hn hst ht hπ hi hr hs h
  have hz := tiny_pos (zero_lt_one.trans_le hn)
  have hc {n : ℕ} (e : Order n) : 0 ≤ fullCost μ₀ V t e :=
    raw_nonneg (n := n) t (curve μ₀ V e t)
  have hd : 0 ≤ PairPath.defect μ₀ V t := observe_nonneg (n := 2) _ _
  obtain ⟨ha,hb⟩ := power_budget hz (tiny_small hn) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hst)))
    h.first h.second h.third h.fourth h.defect (hc _) (hc _) hd
  refine ⟨(h₂ z.cube rfl ht hπ hi hr hs).trans ((mul_le_mul_of_nonneg_left ha hA).trans_eq
    (mul_assoc ..).symm),?_⟩
  obtain ⟨U,hU⟩ := hi.field.bound
  obtain ⟨hR,hRS⟩ := physicalThirdGeneratorRemainder_regular μ₀ (peeling t)
    (abs_nonneg U) V hi.measurable (fun z => (hU z).trans (le_abs_self U))
    (joiner _ _) (joiner_cont (HeatVectors.a z) t) (station hs)
  exact (cost_raw tripleOrder hR hRS t).trans ((h₃ z.cube rfl ht hπ hi hs tripleOrder).trans
    (mul_le_mul_of_nonneg_left hb hB))

end Angular
end Critical.Shield.Method

