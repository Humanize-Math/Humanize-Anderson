import Critical.SpatialKernelAdjust

/-! A resolvent identity moving the observation to the mesh point,
with no perturbative smallness assumption on the screen discrepancy. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

def response (y : Contact Z β) (z : Z) (t : ℝ) (x : UnitTorus) :=
  t⁻¹ • y.G z (loadVector y t x)

variable {v₀ : Visit (law P : Measure (Space Ω)) scope} {ω : Space Ω}
  {y : Contact (Space Ω) β}

theorem Frozen.response_bound (h : Frozen v₀.p v₀.j w y) (hu : y.S ≤ v₀.time)
    (p : Track v₀ ω) (x : UnitTorus) (f : EuclideanRealL2) :
    ‖response y ω v₀.time x - (p.u 0 f : UnitTorusL2)‖ ≤ β⁻¹*
      (‖adapted y v₀.time x - (v₀.site.window ω).view.adjoint f‖ +
      ‖changeTerm y v₀.time (p.u 0 f) - changeTerm y v₀.time (freeVector y v₀.time x)‖) := by
  let t := v₀.time
  let F := (v₀.site.window ω).view.adjoint f
  let u := p.u 0 f
  have ht : 0 < t := v₀.p.r.pos _
  have hx : y.b.A ω u + Screen.corr y.a t u = t⁻¹ • F := by
    rw [h.phase,h.symbol,← Complex.coe_smul]
    exact (p.level 0).stage.eqn.apply_inverse _
  have he : Screen.corr y.a y.S = y.a.L y.s := by
    rw [Screen.corr,Contact.S,RealAxis.HeatSymbol.time,Real.sqrt_sq (Real.exp_pos _).le,
      Real.log_exp,neg_neg]
  have h₁ : t • y.T ω u = F + changeTerm y t u := by
    rw [Contact.T,screened_apply,changeTerm,he,eq_sub_of_add_eq hx]
    rw [smul_add,smul_sub,smul_inv_smul₀ ht.ne']
    abel
  have h₂ : response y ω t x - (u:UnitTorusL2) =
      t⁻¹ • y.G ω ((adapted y t x - F) -
        (changeTerm y t u - changeTerm y t (freeVector y t x))) := by
    have eh : (adapted y t x - F) -
        (changeTerm y t u - changeTerm y t (freeVector y t x)) =
        loadVector y t x - t • y.T ω u := by
      rw [h₁,adapted]
      abel
    rw [eh,map_sub,LinearMapClass.map_smul_of_tower,(y.inverse ω).inverse_apply,
      smul_sub,inv_smul_smul₀ ht.ne',response]
  rw [h₂,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hb : ‖y.G ω‖ ≤ t/β :=
    (show ‖y.G ω‖ ≤ y.S/β from (y.solve ω).choose_spec.2).trans
      (div_le_div_of_nonneg_right hu y.pos.le)
  refine (mul_le_mul_of_nonneg_left ((y.G ω).le_of_opNorm_le hb _) (inv_nonneg.mpr ht.le)).trans ?_
  rw [← mul_assoc,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr y.pos.le)

theorem normalized_pair (y : Contact Z β) (ω : Z) (ht : 0 < t)
    (X Y : UnitTorus) :
    ‖⟪loadVector y t X,response y ω t Y - freeVector y t Y⟫_ℂ‖ =
      t^3*‖⟪y.quarterVector X,(y.G ω-y.a.shortGreen y.s) (y.quarterVector Y)⟫_ℂ‖ := by
  rw [freeVector,green_eq,response,loadVector,loadVector,LinearMapClass.map_smul_of_tower,
    smul_smul,show t⁻¹*t^2=t from by rw [pow_two,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul],
    ← smul_sub,← ContinuousLinearMap.sub_apply,← Complex.coe_smul,← Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),Complex.norm_real,
    Real.norm_of_nonneg ht.le,← mul_assoc,pow_succ t 2]

theorem raw_bound (y : Contact Z β) (ω : Z) (hu : y.S ≤ t) (X Y : UnitTorus) :
    y.S^2*‖y.rawKernel (le_refl (1/4:ℝ)) ω (X,Y)‖ ≤
      ‖⟪loadVector y t X,response y ω t Y - freeVector y t Y⟫_ℂ‖ := by
  rw [normalized_pair _ _ (y.positive.trans_le hu),y.quarter_sandwich,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg y.positive.le,← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.positive.le hu _) (norm_nonneg _)

end Critical.Shield.Spatial
