import Critical.JointHighProbeNorm

/-! Translation of both terms of the centered difference with
one and the same stationary tape. -/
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

def comparison (P : ProbabilityMeasure Ω) (b : Look Ω m) (j : ℕ)
    (f g : EuclideanRealL2) (z : Space Ω) :=
  b.reading P j f g (b.prev j) (b.date j) z - b.reading P j f g b.index b.firstDate z

theorem pair_eq (b : Look Ω m) (j : ℕ) (e g : Endpoint)
    (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp b.x))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp b.x))
    (V : Space Ω → UnitTorusOperator) (z : Space Ω) :
    let T := torusTranslationIsometry b.u
    radiusTime b.x * Flux.pair (b.smooth j e.test) (b.smooth j g.test) (V z) =
      Flux.pair (T (b.profile j e he)) (T (b.profile j g hg)) (V z) := by
  intro T
  have ht : radiusTime b.x*((Real.exp b.x)⁻¹*(Real.exp b.x)⁻¹) = 1 := by
    rw [← sq,inv_pow,radiusTime,mul_inv_cancel₀ (sq_pos_of_pos (Real.exp_pos _)).ne']
  rw [b.smooth_profile j z e he,b.smooth_profile j z g hg]
  simp only [Flux.pair_apply,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,← mul_assoc]
  rw [← mul_assoc] at ht
  rw [ht,one_mul]

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    {T : ℝ}

theorem centered_law (hmv : MovingProbes m) (n j : ℕ)
    (hseg : Scan.Segment (full (a.visit n)) (v n).index ((v n).prev j)
      (v n).firstDate ((v n).date j) (Real.exp (v n).x) 20)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (d : Scan.Probe (Real.exp (v n).x) T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair ((v n).profile j e he) ((v n).profile j g hg) V) (t : ℝ) :
    let b := v n
    let r := full (a.visit n)
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * b.comparison P j e.test g.test z|} =
      (supply P).real {z | t < |Scan.reading r d (b.prev j) (b.date j) z -
        Scan.reading r d b.index b.firstDate z|} := by
  intro b r
  let c := (Scan.weight e g)⁻¹
  let F := b.profile j e he
  let G := b.profile j g hg
  let T := torusTranslationIsometry b.u
  have hc : ∀ (V : Space Ω → UnitTorusOperator) z,
      c * centeredKernelStatistic (supply P) (fun u =>
        radiusTime b.x*Flux.pair (b.smooth j e.test) (b.smooth j g.test) (V u)) z =
        Scan.amount (supply P) c (T F) (T G) V z := by
    intro V z
    simp only [Scan.amount,centeredKernelStatistic,b.pair_eq j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : ∀ V z, centeredKernelStatistic (supply P) (fun u => d.eval (V u)) z =
      Scan.amount (supply P) c F G V z := by
    intro V z
    simp only [centeredKernelStatistic,Scan.amount,hd]
    rfl
  have hr := (a.visit n).allowed
  have heq := coupled_law r hr hmv hseg.indices hseg.last hseg.start hseg.stop c F G b.u t
  dsimp only at heq
  have hu : courseField b.a (b.prev j) (b.date j) =
      r.field (b.prev j) (b.date j) := track_field r hr hseg.last hseg.stop
  have hl : courseField b.a b.index b.firstDate = r.field b.index b.firstDate :=
    track_field r hr (hseg.indices.trans hseg.last) hseg.start
  change (supply P).real {z | t < |c * b.comparison P j e.test g.test z|} = _
  simp only [comparison,reading,Scan.reading,mul_sub,hc,hh,hu,hl]
  exact heq

end Journey
end PointCut.Look
end Critical.Shield.Method
