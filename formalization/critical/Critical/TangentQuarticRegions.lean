import Critical.TangentQuarticFlags
import Critical.SpatialReads
import Critical.AlarmGroups
import FixedMass.ScreeningCellColouring

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialQuarticObjectiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialQuarticObjectiveProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method ProbabilityTheory
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {hG : matrixCube G (1/8)}


variable {J θ : ℝ}



variable {I : Type} {E : I → Set (Space Ω)} {c : I → UnitTorus}

theorem reads_measurable {A : Set (Space Ω)} (h : Reads W₀ φ a x s A) : MeasurableSet A := by
  rcases h with rfl|⟨j,_,_,_,U,hu,rfl,_⟩
  · exact MeasurableSet.empty
  exact hu.preimage (m.data_measurable W₀ φ a.i a.r j)

/-- Combining the recorded layers at the largest available index leaves
the spatial regions unchanged. Thus all the tests in a separated family
use independent fragments of the original and the auxiliary noises. -/
theorem reads_independent (he : ∀ i, Reads W₀ φ a (c i) s (E i))
    (h₀ : ∃ j < a.r.k, m.padding φ a.i a.r j ≤ s)
    (hd : ∀ i j : I, i ≠ j → 4*s < dist (c i) (c j)) :
    iIndepFun (fun i => flag (E i)) (supply P) := by
  classical
  let S := (Finset.range a.r.k).filter (fun j => m.padding φ a.i a.r j ≤ s)
  have hS : S.Nonempty := by
    obtain ⟨j,hj,hp⟩ := h₀
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hp⟩⟩
  let k := S.max' hS
  have hk : k ∈ S := S.max'_mem hS
  obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hk
  have hh (i : I) : m.localized W₀ φ a.i a.r k (testing s (c i)) (E i) := by
    rcases he i with hz|⟨j,hj',_,hj'',h⟩
    · exact ⟨∅,MeasurableSet.empty,hz,fun _ _ _ h => h.elim⟩
    exact read_resize (a:=a) h (Finset.le_max' _ _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj',hj''⟩)) le_rfl
  unfold Method.localized at hh
  choose Y hY hm hloc using hh
  let X (i : I) := flag (Y i)
  have hx : (fun i => flag (E i)) =
      (fun i z => X i (m.data W₀ φ a.i a.r k z)) := by
    funext i z
    rw [hm]
    simp only [flag,X,Set.indicator,Set.mem_preimage]
  rw [hx]
  refine separated_groups W₀ φ a.i m a.r k (Finset.mem_range.mp hj)
    (fun i => testing s (c i)) (fun i => testing (2*s) (c i))
    (fun _ => Metric.isClosed_closedBall.isCompact) ?_ ?_ X (fun i => flag_measurable (hY i)) ?_
  · intro i x hx z hz
    exact (dist_triangle z x (c i)).trans ((add_le_add
      ((Metric.mem_closedBall.mp hz).trans hp) (Metric.mem_closedBall.mp hx)).trans_eq (two_mul _).symm)
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have hc := (dist_triangle (c i) x (c j)).trans (add_le_add
      ((dist_comm _ _).trans_le (Metric.mem_closedBall.mp h₁)) (Metric.mem_closedBall.mp h₂))
    exact (not_le.mpr (hd i j hij)) (hc.trans_eq (by ring))
  · intro i u v hu
    have hz : u ∈ Y i ↔ v ∈ Y i :=
      ⟨hloc i _ _ hu,hloc i _ _ (fun b x hx => (hu b x hx).symm)⟩
    simp only [X,flag,Set.indicator,hz]

abbrev MeshIndex (n : ℕ) := Fin 4 → Fin n

theorem grid_flags {b n : ℕ} (hn : 0 < n)
    (E : MeshIndex n → Set (Space Ω)) (he : ∀ i, Reads W₀ φ a (unitScreeningGridCentre n i) s (E i))
    (h₀ : ∃ j < a.r.k, m.padding φ a.i a.r j ≤ s)
    (hb : 4*s ≤ (b:ℝ)/(n:ℝ)) :
    ∃ c : MeshIndex n → Fin ((2*b+1)^4), ∀ k,
      iIndepFun (fun i : {i // c i = k} => flag (E i.1)) (supply P) := by
  obtain ⟨c,hc⟩ := exists_unitScreeningGrid_colouring hn b
  refine ⟨c,fun k => reads_independent
    (c:=fun i : {i // c i = k} => unitScreeningGridCentre n i.1)
    (E:=fun i : {i // c i = k} => E i.1) (fun i => he i.1) h₀ ?_⟩
  intro i j hij
  exact hb.trans_lt (hc i.1 j.1 (fun h => hij (Subtype.ext h)) (i.2.trans j.2.symm))

end Critical.Shield.Spatial.Quartic
