import Critical.JointHighMorrey

/-! The tested linear terms in the actual inverse equation converge
with the correct normalization. Only the potential paired with the
response requires a probabilistic selection argument. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K : ℝ} {v : ℕ → Look Ω m} {ω : ℕ → Space Ω}
    {R : Point.High.Inverse} {h : EuclideanRealL2}

def product (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) (k : UnitTorusL2) :=
  let u := scaled (Real.exp b.x) (b.inverse z) ((b.window z).view.adjoint f)
  radiusTime b.x * (⟪k,-(b.a.pre b.j).V z u⟫_ℂ).re

theorem Valid.test (hb : b.Valid W φ L B J rates e K) (z : Space Ω)
    (f : EuclideanRealL2) (k : UnitTorusL2) :
    let w := b.window z
    let u := hb.response z f
    w.t * (⟪k,w.a.D u⟫_ℂ).re + w.t * (⟪k,Screen.corr w.a w.t (u:UnitTorusL2)⟫_ℂ).re =
      (⟪k,w.view.adjoint f⟫_ℂ).re + b.product z f k := by
  intro w u
  obtain ⟨G,hG,hk,ha⟩ := hb.record.origin.reference b.j
  have hd : (b.a.pre b.j).ref.D = w.a.D := by
    change (b.a.pre b.j).ref.D = b.a.a.D
    rw [hk,ha,matrixKinetic_eq_heat]
  have hi : Local.op w.a ((b.a.pre b.j).A z) w.t u =
      ((w.t⁻¹:ℝ):ℂ) • w.view.adjoint f := (hb.solve z).apply_inverse _
  rw [Local.op_apply,Sample.apply,hd] at hi
  have hh := congrArg (fun y => (⟪k,y⟫_ℂ).re) hi
  simp only [inner_add_right,Complex.add_re,inner_smul_right,Complex.re_ofReal_mul] at hh
  have hx := congrArg (w.t * ·) hh
  dsimp only at hx
  rw [← mul_assoc,mul_inv_cancel₀ w.pos.ne',one_mul] at hx
  rw [product,← hb.response_eq z,inner_neg_right,Complex.neg_re]
  change _ = _ + w.t * (-(⟪k,(b.a.pre b.j).V z (u:UnitTorusL2)⟫_ℂ).re)
  linarith only [hx]

def Tested (R : Point.High.Inverse) (h : EuclideanRealL2) : Prop :=
  ∀ f k : RareWeakPDETest,
    ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,Point.High.correction (R f.asLp)⟫_ℝ -
      (∫ x, h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ

def Products (v : ℕ → Look Ω m) (ω : ℕ → Space Ω)
    (h : EuclideanRealL2) (R : Point.High.Inverse) : Prop :=
  ∀ f : RareWeakPDETest, ∃ d : TestingScale (fun n => (v n).window (ω n)),
    ∀ k : RareWeakPDETest, Tendsto (fun i =>
      (v i.2).product (ω i.2) f.asLp (d.test k i)) rareIteratedLimit
      (𝓝 (∫ x, h x*k.value x*R f.asLp x))

private theorem finish {a b c d : ℝ} {A B C D : ℕ × ℕ → ℝ}
    (ha : Tendsto A rareIteratedLimit (𝓝 a)) (hb : Tendsto B rareIteratedLimit (𝓝 b))
    (hc : Tendsto C rareIteratedLimit (𝓝 c)) (hd : Tendsto D rareIteratedLimit (𝓝 d))
    (he : ∀ i, A i + B i = D i + C i) :
    a + b - c = d := by
  have hh := tendsto_nhds_unique ((ha.add hb).congr he) (hd.add hc)
  linarith only [hh]

theorem Limits.tested (hl : Limits v ω R)
    (hv : ∀ n, (v n).Valid W φ L B J rates e K)
    (hN : Tendsto (fun n => (v n).N) atTop atTop)
    (hp : Products v ω h R) : Tested R h := by
  intro f k
  obtain ⟨G,hG,hg,ha⟩ := matrices hv hN
  obtain ⟨d,hd⟩ := hp f
  let w n := (v n).window (ω n)
  have he (n) : (w n).a = matrixHeat (G n) (hG n) := ha n
  have ht : Tendsto (fun n => (w n).t/(w n).t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (w n).pos.ne').symm
  have hu := fun n => (hv n).bound (ω n) f.asLp
  have hw := hl.response hv f.asLp
  refine finish (d.kinetic hG hg he hu hw k)
    (d.correction hG hg he (fun n => (w n).pos) zero_lt_one ht hu hw k)
    (hd k) (d.forcing k f.asLp) (fun i => ?_)
  exact (hv i.2).test (ω i.2) f.asLp (d.test k i)

end PointCut.Look
end Critical.Shield.Method
