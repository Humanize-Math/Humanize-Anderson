import Critical.JointHighInitialCells

/-! Reduction of the microscopic discrepancy to the centered
quadratic correction, off the single clipping event. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 228000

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

theorem Valid.early_index (h : b.Valid W φ L B J rates e K)
    (hn : 2 ≤ b.N) (hu : ¬ b.Late) : b.index = 0 := by
  obtain ⟨s,hs⟩ := h.cut hn
  rw [← hs]
  cases s with
  | initial _ => rfl
  | mesh i _ hl _ => exact (hu ((b.a.r.logPoint_mono (Nat.zero_le i)).trans hl)).elim

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    {T : ℝ}

def first (n j : ℕ) (f g : EuclideanRealL2) :=
  let b := v n
  centeredKernelStatistic (supply P) (fun z =>
    radiusTime b.x*Flux.pair (b.smooth j f) (b.smooth j g) (Boot.first (a.visit n) z))

theorem first_eq (n j : ℕ) (hN : 2 ≤ (v n).N) (ht : ¬ (v n).Late)
    (f g : EuclideanRealL2) (z : Space Ω)
    (hz : z ∉ changed φ (Seed.copy W 0) B (v n).a.i) :
    (v n).initialPart W φ j f g z = a.first n j f g z := by
  let b := v n
  let V := a.visit n
  let F := b.smooth j f
  let G := b.smooth j g
  let t := radiusTime b.x
  have hp : 0 < V.time := V.p.r.pos _
  have hx : V.time • Flux.pair (((t/V.time:ℝ):ℂ) • F) G = t • Flux.pair F G := by
    ext A
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Flux.pair_apply,inner_smul_left,
      Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    field_simp
  obtain ⟨_,hc⟩ := V.allowed.born
  have hh := Boot.centered_pair (v := V) hc (((t/V.time:ℝ):ℂ) • F) G z hz
  dsimp only at hh
  rw [hx] at hh
  have hs : Boot.start V = b.a.r.logPoint 0 := a.rlog n _ (Nat.zero_le _)
  have he : courseField b.a 0 (b.a.r.logPoint 0) = (full V).field 0 (Boot.start V) := by
    rw [← hs]
    exact track_field (full V) V.allowed (Nat.zero_le _) (Boot.start_region V)
  rw [initialPart,(a.valid n).early_index hN ht,firstDate,if_neg ht,fromCut,if_neg ht,reading,he]
  exact hh.symm

theorem first_law {c : ℝ} (hmv : MovingProbes m) (n j : ℕ)
    (h : (a.visit n).p.Born W φ (L+1) B c)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/Real.exp (v n).x))
    (d : Scan.Probe (Real.exp (v n).x) T)
    (hd : ∀ V, d.eval V = (Scan.weight e g)⁻¹ *
      Flux.pair ((v n).profile j e he) ((v n).profile j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(Scan.weight e g)⁻¹ * a.first n j e.test g.test z|} =
      (supply P).real {z | t < |Boot.testAt (a.visit n) d z|} := by
  let b := v n
  let c := (Scan.weight e g)⁻¹
  let F := b.profile j e he
  let G := b.profile j g hg
  let T := torusTranslationIsometry b.u
  let U := Boot.first (a.visit n)
  have hc : ∀ z, c * a.first n j e.test g.test z =
        Scan.amount (supply P) c (T F) (T G) U z := by
    intro z
    simp only [first,Scan.amount,centeredKernelStatistic,(v n).pair_eq j e g he hg (Boot.first (a.visit n)),mul_sub,integral_const_mul]
    rfl
  have hh : Boot.testAt (a.visit n) d = Scan.amount (supply P) c F G U := by
    simp only [Boot.testAt,Scan.amount,hd]
    rfl
  change (supply P).real {z | t < |c * a.first n j e.test g.test z|} = _
  simp only [hc,hh]
  exact Boot.shift h hmv c F G b.u t

end Journey
end PointCut.Look
end Critical.Shield.Method
