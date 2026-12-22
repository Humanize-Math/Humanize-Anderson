import Critical.ClockCutPowers

/-! Numerical control of the unscaled connected packet by the prefix hierarchy. -/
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




open Tree


theorem four_load {X : ℝ} {V D : Space Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol}
    (hi : Inputs V D a t) (hs : Stationary μ₀ V t)
    (hx : fullCost μ₀ V t fourOrder ≤ X) :
    loadAt μ₀ V 4 t ≤ X*scaling 4 t := by
  have hh := (cost_raw fourOrder (hi.tensor_cont μ₀) (station hs) _).trans hx
  have he : Force.cost 0 t (tensor (I:=Fin 4) μ₀ V t) = loadAt μ₀ V 4 t / scaling 4 t := by
    simp only [Force.cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul,scaling,loadAt]
    change _ / (Real.exp t)^8 = _ / (Real.exp t)^4
    field_simp; ring
  exact (div_le_iff₀ (scaling_pos 4 t)).mp (he.symm.le.trans hh)

theorem first_load {X : ℝ} {V D : Space Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol}
    (hi : Inputs V D a t) (hs : Stationary μ₀ V t)
    (hx : fullCost μ₀ V t physicalMeanEndpointOrder ≤ X) :
    radiusTime t*loadAt μ₀ V 1 t ≤ X := by
  have hh := (cost_raw physicalMeanEndpointOrder (hi.tensor_cont μ₀) (station hs) _).trans hx
  refine le_trans (le_of_eq ?_) hh
  simp only [Force.cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul,radiusTime,loadAt]
  change _ = _ / (Real.exp t)^2
  field_simp; ring

theorem movement {C D Q K L o : ℝ} {V U : Space Ω → UnitTorusOperator} {z : Record.Box}
    (hi : Inputs V U (HeatVectors.a z) t) (hs : Stationary μ₀ V t)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 0 ≤ Q)
    (hn : 1 ≤ N) (ht : radiusTime t ≤ N⁻¹)
    (hp : PairHeat.charge μ₀ V ≤ K/N) (hw : Powers μ₀ V N t o)
    (h₅ : loadAt μ₀ V 5 t ≤ ((1+L)*tiny N^1755 + tiny N^1518*Real.exp (-(t-o)))*scaling 5 t)
    (hΔ : (∫ p, ‖Tree.delta μ₀ V z t t p‖) ≤
          (C*tiny N^1262+D*tiny N^1005 * Real.exp (-(t-o)))*radiusTime t) :
    FourPoint.expense μ₀ V z t (Q*tiny N^988) ≤ FourPoint.envelope
      (FourPoint.bulk K L C Q*tiny N^1755) (FourPoint.strip K D*tiny N^1262) o t := by
  have h₃ := (cost_raw tripleOrder (hi.tensor_cont μ₀) (station hs) _).trans hw.third
  rw [cost_three] at h₃
  have h₃' : loadAt μ₀ V 3 t ≤ tiny N^1006 * radiusTime t := (div_le_iff₀ (scaling_pos 3 t)).mp h₃
  have h₄ := four_load hi hs hw.fourth
  rw [FourPoint.scale_four] at h₄
  have ho : scaling 5 t = radiusTime t^3 := by
    change Real.exp t^6 = (Real.exp t^2)^3;ring
  rw [ho] at h₅
  have hn' := zero_lt_one.trans_le hn
  rw [div_eq_mul_inv,← tiny_512 hn'] at hp
  rw [← tiny_512 hn'] at ht
  have hpos : 0 ≤ PairHeat.charge μ₀ V := ProbabilityTheory.variance_nonneg _ _
  unfold FourPoint.expense FourPoint.fee FourPoint.splitCharge
  rw [abs_of_nonneg hpos]
  exact FourPoint.powers hk hc hd hq (tiny_pos hn') (tiny_small hn) (Mass.pos t) ht
    (Real.exp_pos _).le hpos hp (first_load hi hs hw.first)
    (FourPoint.mass_pos _ _ _ _) h₃' (FourPoint.mass_pos _ _ _ _) h₄ h₅ hw.defect
    (integral_nonneg fun _ => norm_nonneg _) hΔ

end Angular
end Critical.Shield.Method

