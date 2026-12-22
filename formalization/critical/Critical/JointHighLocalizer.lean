import Critical.JointHighProjection
import Critical.AlarmRawMoving

/-! Scale-normalized commutator for an arbitrary observation, including
the final layer. -/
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

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

open Classical

theorem Valid.prepared (h : b.Valid W φ L B J rates e K) (z : Space Ω) :
    Decay.Prepared ((b.a.pre b.j).V z) (Real.exp b.x) heatCost := by
  have hh {p : Course (Space Ω) m} (ho : p.Origin W φ (L+1) B) {k : ℕ} (hk : k ≤ p.r.k)
      {w : ℝ} (hw : 0 < w) (hl : p.r.t k ≤ w^2) :
      Decay.Prepared ((p.pre k).V z) w heatCost := by
    obtain ⟨_,i,c,_,G,hG,hn,r,fit,start,_,_,_,rfl⟩ := ho
    let d := matrixKinetic G hG
    let a := matrixHeat G hG
    let u := m.data W φ i r k z
    have he : (m.startAt i r B c d a hn k k).V u =
        (m.live W φ i r B c d a hn k).start.V z := by
      unfold u
      cases k with
      | zero => rfl
      | succ k =>
        exact m.same_potential W φ i r B c d a hn (k+1) z k (Nat.le_succ k) (fun _ => true)
    have hc : Decay.Prepared ((m.startAt i r B c d a hn k k).V u) w heatCost :=
      tape_cost_closed i m r B c d a hn k fit start.good k hk hw hl u
    rw [he] at hc
    intro ψ k g h₁
    exact hc g h₁
  have hl := (b.a.r.onArc h.level h.arc).before
  change _ ≤ (Real.exp (- -b.x))^2 at hl
  rw [neg_neg] at hl
  intro ψ k g h₁
  exact hh h.record.origin h.level (Real.exp_pos b.x) hl g h₁

def localizer (b : Look Ω m) (c : Lens) :=
  Screen.multiplication (c.onTorus (Real.exp b.x) b.u)

theorem lift_cut (b : Look Ω m) (z : Space Ω) (c : Lens)
    (hw : Real.exp b.x*(c.width+1) < 1/2) (f : EuclideanRealL2) :
    (b.window z).view.adjoint (c.act f) = b.localizer c ((b.window z).view.adjoint f) := by
  let y := b.window z
  letI : Fact (0 < y.L) := ⟨y.lpos⟩
  have h : y.L⁻¹ = Real.exp b.x := by rw [show y.L = _ from b.length_eq z,inv_inv]
  apply ext_inner_right ℝ
  intro u
  have ht (x : UnitTorusL2) : ⟪b.localizer c x,u⟫_ℝ = ⟪x,b.localizer c u⟫_ℝ := by
    rw [localizer,real_pair,real_pair,HalfMask.symmetric]
  rw [ht,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,c.symmetric]
  have hu := c.chart_mul b.u y.L (by rwa [h]) u
  rw [h] at hu
  exact congrArg (fun x => ⟪f,x⟫_ℝ) hu.symm

theorem Valid.comm (h : b.Valid W φ L B J rates e K) (z : Space Ω)
    {κ : ℝ} (hk : Slope (10*q.setup.δ) κ) (hπ : 2*Real.pi*Real.exp b.x ≤ 1)
    {c : Lens} {r : ℝ} (hc : c.Flat r) (hr : 0 < r)
    (hw : Real.exp b.x*(c.width+1/r) < 1/2) :
    ‖b.localizer c*b.inverse z - b.inverse z*b.localizer c‖ ≤
      HalfMask.price (10*q.setup.δ) κ * (r/Real.exp b.x)*(Real.exp b.x)^3 := by
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hw' := Real.exp_pos b.x
  have hu := exp_le b.a h.arc
  obtain ⟨G,hG,hD,hA⟩ := h.record.origin.represent b.j
  let p : Medium b.a.a (b.a.pre b.j).ref (radiusTime b.x) (10*q.setup.δ) :=
    ⟨(b.a.pre b.j).V z,(b.a.pre b.j).symm z,h.domain z⟩
  have hh {A : RealAxis.HeatSymbol} {D : Kinetic}
      (a : Medium A D ((Real.exp b.x)^2) (10*q.setup.δ))
      (ha : A = matrixHeat G hG) (he : D = matrixKinetic G hG)
      (hp : Decay.Prepared a.U (Real.exp b.x) heatCost) :
      ‖b.localizer c*a.step.R - a.step.R*b.localizer c‖ ≤
        HalfMask.price (10*q.setup.δ) κ * (r/Real.exp b.x)*(Real.exp b.x)^3 := by
    subst A D
    exact HalfMask.inverse_comm hw' hu hd hk.1 (hk.2 hw' hu hπ hG a hp)
      _ (div_pos hr hw') (hc.physical hr hw' hw b.u)
  exact hh p hA hD (h.prepared z)

theorem Valid.response_real (h : b.Valid W φ L B J rates e K) (z : Space Ω)
    (f : EuclideanRealL2) :
    unitTorusL2Conjugation (h.response z f) = (h.response z f:UnitTorusL2) := by
  let g := ((((radiusTime b.x)⁻¹:ℝ)):ℂ) • (b.window z).view.adjoint f
  have he := h.record.origin.reflects b.j z (Mass.pos b.x)
  have hm : Local.op b.a.a ((b.a.pre b.j).A z) (radiusTime b.x) (h.response z f) = g :=
    (h.solve z).apply_inverse _
  have hh := (h.solve z).inverse_apply (unitTorusDomainConjugation (h.response z f))
  have hg : unitTorusL2Conjugation g = g := by
    unfold g
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,Window.lift_real]
  rw [he _,hm,hg] at hh
  exact hh.symm

end PointCut.Look
end Critical.Shield.Method
