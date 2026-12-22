import PaperAlignment.KineticDomain

/-! Simultaneous comparison and exclusion for the same selected physical sample. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingActivationUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}


variable {F : KineticMatrix} {x : Series v z} {κ α : ℝ} (h : F.det ≠ 0)


structure Activated (x : Series v z) (sp : Sparse W v z) (V : H) (J : ℝ) : Prop where
  current : ∀ f, Nonempty (PhysicalSolution h V (x.R 0 f) f zero_lt_one)
  back : ∀ e, IdentifiedRay h x V e J
  order : Tendsto (fun n => (v n).j) atTop atTop → ∀ {κ : ℝ}, 0 < κ → κ ≤ 1 →
    ‖V‖ ≤ (1-κ)*sharpConstant (Fᵀ*F) → ∀ d, Domain h x sp V κ d

theorem activated (hr : ∀ n, (v n).p.Origin W φ L B)
    (sp : Sparse W v z) (hg : FixedLimit F v)
    (hm : ∀ d f, x.Moved d f V)
    (hy : Tendsto (fun n => (v n).j) atTop atTop →
      ∃ (ρ : ℕ → ℕ) (ht : StrictMono ρ), Nonempty ((x.sub ht).Marked J)) :
    Activated hg.det x sp V J := by
  refine ⟨fun f => solution_of_moved hg.det (hm 0 f) hr sp hg.matrices zero_lt_one x.current,
    identified_of_moved hg.det hr sp hg.matrices hm hy,?_⟩
  intro hj κ hk hk' hv d
  exact domain_moved hg.det hr hj hg.matrices sp hk hk' hv d (hm d)

theorem Activated.low {p : LowIndex v z} {sp : Sparse W v z}
    (hy : Activated h x sp V J) (a : CubeRays F p e)
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hv : ‖V‖ ≤ (99/100)*sharpConstant (Fᵀ*F))
    (hj : 1 ≤ J) (hb : 8*(10*q.setup.δ)*J < 1/100) : False :=
  exclude_low h x a hr (hy.back e) hv hj hb

theorem Activated.high {p : HighIndex v z} {sp : Sparse W v z} {f : H}
    (hy : Activated h x sp V J)
    (hr : ∀ n, unitTorusL2Conjugation
      ((windows v z n).probes.p (p n).i (p n).y) = (windows v z n).probes.p (p n).i (p n).y)
    (hl : Tendsto (fun n => (windows v z n).view
      ((windows v z n).probes.p (p n).i (p n).y)) atTop (𝓝 f))
    (hf : ‖f‖ ≤ 1) (hv : ‖V‖ ≤ (99/100)*sharpConstant (Fᵀ*F)) (hH : 100 < m.H-3) : False := by
  obtain ⟨he⟩ := hy.current f
  exact exclude_high h x (p := p) hr hl hf he hv hH

theorem initial_activated {K : ℕ} (a : Shield.Alarm.Direct.Profile W φ L B v z V K)
    (hg : FixedLimit F v) (sp : Sparse W v z) (x : Series v z) (J : ℝ) :
    Activated hg.det x sp V J := by
  apply activated a.origin sp hg (moved_raw hg.det a hg.matrices sp x)
  intro hj
  obtain ⟨n,hn,hu⟩ := ((hj.eventually (eventually_gt_atTop K)).and a.bounded).exists
  exact (not_lt.mpr hu hn).elim

end Critical.Modes.Anisotropic
