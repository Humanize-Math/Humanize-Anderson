import Critical.ClockTreeWeights

/-! The four actual cumulant bounds and the projected covariance remainder. -/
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


structure Powers (μ : Measure (Space Ω)) (V : Space Ω → UnitTorusOperator) (N t s : ℝ) : Prop where
  first : fullCost μ V t physicalMeanEndpointOrder ≤ tiny N^494
  second : fullCost μ V t coarseCovarianceOrder ≤ tiny N^494
  third : fullCost μ V t tripleOrder ≤ tiny N^1006
  fourth : fullCost μ V t fourOrder ≤ tiny N^1262
  defect : PairPath.defect μ V t ≤ tiny N^1016+tiny N^511*Real.exp (-(t-s))

theorem slot_powers (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Powers μ₀ (r.field j t) N t (r.logRadius 0) := by
  obtain ⟨C,hC,hp⟩ := projected_pair (scope:=scope) h hb d
  have ha := raw_bound (scope:=scope) h hb d (n:=1) (u:=494) (by decide)
    (by decide) (by decide) (fun {N _ _ _ _} hN hh => by
      have he : budget N * small N^7 = tiny N^496/2 := quota_eq hN 1
      exact hh.first.trans (he.le.trans (half_le_self (by have := tiny_pos hN; positivity))))
  have hb' := raw_bound (scope:=scope) h hb d (n:=2) (u:=494) (by decide)
    (by decide) (by decide) (fun {N _ _ _ _} hN hh => by
      have he : budget N * small N^7 = tiny N^496/2 := quota_eq hN 1
      refine hh.second.trans ?_
      rw [← mul_div_assoc,he]
      have := tiny_pos hN
      linarith only [show 0 ≤ tiny N^496 by positivity])
  have hc := raw_bound (scope:=scope) h hb d (n:=3) (u:=1006) (by decide)
    (by decide) (by decide) (fun {N _ _ _ _} hN hh => by
      have he : budget N * small N^15 = tiny N^1008/2 := quota_eq hN 3
      exact hh.third.trans (he.le.trans (half_le_self (by have := tiny_pos hN; positivity))))
  have hd := raw_bound (scope:=scope) h hb d (n:=4) (u:=1262) (by decide)
    (by decide) (by decide) (fun {N _ _ _ _} hN hh => by
      have he : budget N * small N^19 = tiny N^1264/2 := quota_eq hN 4
      exact hh.fourth.trans (he.le.trans (half_le_self (by have := tiny_pos hN; positivity))))
  filter_upwards [hp,ha,hb',hc,hd,tiny_margins C] with N hp ha hb' hc hd hε
  intro b hN hv r j hj t ht
  have hh := hp b hN hv r j hj t ht
  refine ⟨ha b hN hv r j hj t ht _,hb' b hN hv r j hj t ht _,hc b hN hv r j hj t ht _,
    hd b hN hv r j hj t ht _,hh.trans ?_⟩
  have hn := b.p.i.length_pos.trans_eq hN
  have hu := tiny_pos hn
  have he : C/N ≤ tiny N^511 := by
    rw [div_eq_mul_inv,← tiny_512 hn,show (512:ℕ) = 511+1 from rfl,pow_succ,
      mul_comm (tiny N^511),← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (hε.trans (by norm_num))
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ tiny N^505 +
    Real.exp (-(t-r.logRadius 0)))).trans_eq ?_
  rw [mul_add,← pow_add]

end Angular
end Critical.Shield.Method

