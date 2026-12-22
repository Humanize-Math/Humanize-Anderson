import Critical.AlarmPackage
import Critical.AlarmBreakdown
import Critical.AlarmCampaign
import Critical.AlarmTensor

/-! Localized integrands and their covariance estimates give the
screened statistics required at the mesoscopic projection cut. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter Function MeasureTheory PAM4D Set Seed
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {V : ℕ → Z → UnitTorusOperator} {L : ℕ → ℝ}
  {ψ : ℕ → C(UnitTorus × UnitTorus, ℝ)} {v D : ℝ}

structure TilingBounds (d : Diagonal μ V L ψ v D) where
  φ : UnitTorusMollifier
  C : ℝ
  B : ℝ
  positive : 0 ≤ C ∧ 0 ≤ B
  range : ∀ᶠ n in atTop, d.r n ≤ 1
  bound : ∀ᶠ n in atTop, ‖ψ n‖ ≤ B/(d.r n)^2
  point : ∀ᶠ n in atTop, ∀ x y, ‖ψ n (x,y)‖ ≤ (B/(d.r n)^2)*coarsePolynomialWeight (d.r n) x
  patches : ∀ᶠ n in atTop, let ρ := L n^(-20:ℝ)*d.r n;
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ C*L n*ρ ∧
      Nonempty (Patches μ (V n) (d.ht n) (ψ n) ρ R (C*ρ^2*L n^4) (C*ρ^2*L n^(-60:ℝ)))

theorem TilingBounds.screened [IsProbabilityMeasure μ] {d : Diagonal μ V L ψ v D} (c : TilingBounds d)
    (hl : Tendsto L atTop atTop)
    (hb : ∀ n, ∃ B : ℝ, ∀ z, ‖V n z‖ ≤ B) :
    Nonempty (Screened (fun _ => μ) d.value L v D) := by
  obtain ⟨K,_,hk⟩ := breakdown c.positive.1 c.positive.2 d.pos.2 d.p
  apply d.screened (k := 9^4-1) hl hb K
  filter_upwards [hl.eventually hk,c.range,c.point,c.bound,d.weighted,c.patches] with
    n hn hr hp hu hw h
  obtain ⟨R,hR,hs,⟨hP⟩⟩ := h
  exact hn (d.kernel n) c.φ (d.hr n) hr rfl hR hs (ψ n) hp hu hw hP

variable {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {b : ℕ → Visit μ valid}

structure CutTests (b : ℕ → Visit μ valid) (M J : ℝ) extends Faults b M where
  f : ℕ → EuclideanRealL2
  step : ∀ n, (b n).Retained
  U : ℕ → ℝ
  pos : ∀ n, 0 ≤ U n
  uniform : ∀ n z, ‖((b n).p.pre (step n).k).V z‖ ≤ U n
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  left : ℕ → ℕ → C(UnitTorus,ℝ)
  right : ℕ → ℕ → C(UnitTorus,ℝ)
  estimates : ∀ (T : Finset ℕ) (q : T → ℚ), ∃ d : Diagonal μ (fun n => (step n).effective)
    (length b) (fun n => physicalCoarseTensorTest (fun i : T => (q i : ℝ))
      (fun i => left n i) (fun i => right n i)) (variance M) (‖∑ i : T, (q i : ℝ) • f i‖^2),
    d.t = t ∧ Nonempty (TilingBounds d)
  limits : Limits b f (fun n z j => (step n).centered ((b n).vector (ht n) (left n j))
    ((b n).vector (ht n) (right n j)) z) bad J

def CutTests.blocks [IsProbabilityMeasure μ] {M J : ℝ} (a : CutTests b M J) (hl : Tendsto (length b) atTop atTop) :
    BlockData b M J where
  toFaults := a.toFaults
  f := a.f
  step := a.step
  left n i := (b n).vector (a.ht n) (a.left n i)
  right n i := (b n).vector (a.ht n) (a.right n i)
  limits := a.limits
  sums T q := Classical.choice (by
    obtain ⟨d,hd,⟨c⟩⟩ := a.estimates T q
    have hu : ∀ n, ∃ B : ℝ, ∀ z, ‖(a.step n).effective z‖ ≤ B :=
      fun n => ⟨_,fun z => (a.step n).effective_norm (a.pos n) z (a.uniform n z)⟩
    have he : (fun n z => ∑ i : T, (q i : ℝ) *
        (a.step n).centered ((b n).vector (a.ht n) (a.left n i))
          ((b n).vector (a.ht n) (a.right n i)) z) = d.value := by
      funext n
      have hh := (a.step n).tensor (a.pos n) (.of_forall (a.uniform n)) (a.ht n)
        (fun i : T => (q i : ℝ)) (fun i => a.left n i) (fun i => a.right n i)
      have hm (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (h : r = s)
          (ψ : C(UnitTorus × UnitTorus, ℝ)) :
          physicalFullKernelCellPairing hr (a.step n).effective ψ univ =
          physicalFullKernelCellPairing hs (a.step n).effective ψ univ := by subst r; rfl
      exact hh.trans (congrArg (centeredKernelStatistic μ) (hm _ _ (a.ht n) (d.ht n)
        (congrFun hd.symm n) _))
    rw [he]
    exact c.screened hl hu)

end Critical.Shield.Alarm

