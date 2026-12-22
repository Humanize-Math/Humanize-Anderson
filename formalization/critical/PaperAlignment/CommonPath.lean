import PaperAlignment.CommonRoll

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D' η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open Topology
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {D₀ : Set ℝ} {f : ℝ → Trajectory.Body}
  {s : Gauge W φ m B N}

namespace KernelPath

private theorem solution_repr (y : Contact (Space Ω) β) (z : Space Ω) :
    let K := Alarm.Mass.green y.a (radiusTime (-y.s))
    K*Ring.inverse (1-(-y.b.V z)*K) = y.G z := by
  let R := y.G z
  let K := y.a.shortGreen y.s
  let U := y.b.V z
  have hh : K - R = R*U*K := by
    have hu := inverse_step (H := -U) (y.inverse z) y.frozen_free (fun u => by
      rw [y.screened_add z,ContinuousLinearMap.neg_apply,add_neg_cancel_right])
    rw [mul_neg,neg_mul] at hu
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hu).trans (neg_neg _))
  have hi : IsUnit (1 - (-U)*K) :=
    (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
  have he : R*(1-(-U)*K) = K := by
    rw [neg_mul,sub_neg_eq_add,mul_add,mul_one,← mul_assoc,← hh,add_sub_cancel]
  have hr : K*Ring.inverse (1-(-U)*K) = R := by
    conv_lhs => lhs; rw [← he]
    rw [mul_assoc,Ring.mul_inverse_cancel _ hi,mul_one]
  dsimp only
  rw [y.green_eq]
  exact hr

variable {D : Set ℝ}

private theorem continuous_operator (a : ℝ → Course (Space Ω) m)
    (hc : ContinuousOn (fun r => Alarm.Mass.green (a r).a (radiusTime t)) D)
    (hv : ∀ᵐ z ∂supply P, ContinuousOn (fun r => ((a r).pre i).V z) D)
    (hx : ∀ r ∈ D, ∃ y, Solution (a r) i t y) :
    ∃ U : ℝ → Space Ω → UnitTorusOperator,
      (∀ r ∈ D, ∀ y, Solution (a r) i t y → U r = y.G) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  let V (r : ℝ) := ((a r).pre i).V
  let K (r : ℝ) := Alarm.Mass.green (a r).a (radiusTime t)
  refine ⟨fun r z => K r*Ring.inverse (1-(-V r z)*K r),?_,?_⟩
  · intro r _ y hy
    funext z
    have hh := solution_repr y z
    dsimp only at hh
    rw [hy.symbol,hy.phase,hy.time] at hh
    exact hh
  filter_upwards [hv] with z hz
  have hh : ContinuousOn (fun r => Ring.inverse (1 - (-V r z)*K r)) D := by
    intro r hr
    obtain ⟨y,hy⟩ := hx r hr
    have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
    rw [← y.green_eq,hy.symbol,hy.phase,hy.time] at hh
    change IsUnit (1 - (-V r z)*K r) at hh
    obtain ⟨v,hv⟩ := hh
    have he : ContinuousAt Ring.inverse (1 - (-V r z)*K r) :=
      hv ▸ NormedRing.inverse_continuousAt v
    exact he.comp_continuousWithinAt (f := fun x => 1 - (-V x z)*K x)
      (continuousWithinAt_const.sub ((hz r hr).neg.mul (hc r hr)))
  exact hc.mul hh

theorem rotating_inverse (s : Gauge W φ m B N) (hf : ContinuousOn f D)
    (hl : ∀ l ∈ D, N ≤ l) (hu : ∀ l ∈ D, l ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ l ∈ D, Trajectory.Body.Safe β J l (f l))
    (hd : D.Countable) (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i) :
    ∃ U : ℝ → Space Ω → UnitTorusOperator,
      (∀ r ∈ D, ∀ y, Solution (s.rolling r (f r)) i t y → U r = y.G) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  let p := s.path id f hf hl hs
  have he : Continuous (fun r : ℝ => (r,t)) := continuous_id.prodMk continuous_const
  have hx : MapsTo (fun r => (r,t)) D (D ×ˢ Set.univ) := fun r hr => ⟨hr,mem_univ t⟩
  have hc := (p.inverse (I := Set.univ)).comp he.continuousOn hx
  simp only [Function.comp_def] at hc
  exact continuous_operator (i := i) (t := t) (P := P)
    (fun r => s.rolling r (f r)) hc (s.rolling_phases id f continuousOn_id hf hl hu hs hd hi)
    (fun r hr => rolling_solution s (hs r hr) (hl r hr) (hu r hr) hi ht)

theorem symbol_approach {l : ℝ} (hl : N ≤ l) (hm : N ≤ M)
    (hx : Trajectory.Body.Safe β J M x)
    (hs : Trajectory.Body.Safe β J l (approach x M l)) :
    (s.rolling l (approach x M l)).a = (s.rolling M x).a := by
  let p := s.rollingPoint l (approach x M l)
  let q := s.rollingPoint M x
  have hp : p.G = G x := by
    unfold p Gauge.rollingPoint
    exact (values _ _ (by rw [max_eq_right hl]; exact hs.toInside)).2.2
  have hq : q.G = G x := by
    unfold q Gauge.rollingPoint
    exact (values _ _ (by rw [max_eq_right hm]; exact hx.toInside)).2.2
  have he {G H : KineticMatrix} (hG : matrixCube G (1/8)) (hH : matrixCube H (1/8))
      (h : G = H) : matrixHeat G hG = matrixHeat H hH := by subst H; rfl
  exact he (matrixCube_of_upper p.symm p.cube) (matrixCube_of_upper q.symm q.cube)
    (hp.trans hq.symm)

end KernelPath
end Critical.Shield.Reset
