import PaperAlignment.PrefixDetection

/-! A single measurable good set for every included level and every
center. Only the finite table and the large-length threshold depend
on the prescribed exponential price. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}

def Simultaneous (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (k : ℕ) (T : ℝ) :=
  ∃ G : Set (Space Ω), MeasurableSet G ∧
    1-Real.exp (-(T*a.i.length)) ≤ (supply P).real G ∧ ∀ ω ∈ G, Detects a k ω

theorem Screens.all_centers (s : Screens W φ m L B (T+10))
    (p : PeelControl W φ q m L B J rates e) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ k ≤ a.r.k,
      withinCap a P (rates.height φ β J * a.i.variance) k →
      priorSafe a P k → Simultaneous P a k T := by
  filter_upwards [s J rates e p,eventually_ge_atTop |q.setup.loss.K|]
    with N hn hl a ha hr k hk hc hs
  obtain ⟨hnum,hcell⟩ := physicalCounts hr.origin (hl.trans_eq ha.symm)
  let v (j : Fin k) (u : Fin (a.r.tiles j).n) :
      Visit (law P : Measure (Space Ω)) (CourseRange W φ m L B) :=
    ⟨a,hr.origin,j,j.isLt.trans_le hk,u,fun i hi => (hs i (hi.trans j.isLt)).safe⟩
  let F (j : Fin k) (u : Fin (a.r.tiles j).n) :=
    (row (v j u)).failures (Shield.Frozen.margin m.H)
  let U := (⋃ j, ⋃ u, F j u)
  let Y := toMeasurable (supply P) U
  have hY : MeasurableSet Y := measurableSet_toMeasurable _ _
  refine ⟨Yᶜ,hY.compl,?_,?_⟩
  · rw [measureReal_compl hY,measureReal_univ_eq_one]
    refine sub_le_sub_left ?_ 1
    have hu : (supply P).real Y = (supply P).real U :=
      congrArg ENNReal.toReal (measure_toMeasurable (μ := supply P) U)
    rw [hu]
    let C := Real.exp (5*a.i.length)
    let D := Real.exp (-((T+10)*a.i.length))
    have hd : 0 ≤ D := (Real.exp_pos _).le
    have hb (j : Fin k) : (supply P).real (⋃ u, F j u) ≤ C*D := by
      have ho : ObservedRecord W φ q m L B J rates a j :=
        ⟨hr,fun i hi => hs i (hi.trans j.isLt),fun i hi => hc i (hi.trans_le j.isLt)⟩
      have he (u) : (supply P).real (F j u) ≤ D := hn (v j u) ha.ge ho
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
        (fun i _ => he i)).trans ?_)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcell _ (j.isLt.trans_le hk)) hd
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
      (fun j _ => hb j)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans hnum)
      (mul_nonneg (Real.exp_pos _).le hd)).trans_eq ?_
    unfold D
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  · intro ω hω j hj y
    let u := (a.r.tiles j).label y
    have hn' : ω ∉ F ⟨j,hj⟩ u := fun h =>
      hω (subset_toMeasurable (supply P) U (mem_iUnion.mpr
        ⟨⟨j,hj⟩,mem_iUnion.mpr ⟨u,h⟩⟩))
    exact Row.detect (v := v ⟨j,hj⟩ u) hn' y ((a.r.tiles j).near y)

end Critical.Shield.Alarm.Selection