import Critical.AlarmPatches
import Critical.AlarmGroups

/-! Compactly supported extensions of the observed part of the tape.
The extension is used solely to evaluate the local proxy. Independence
is proved under the original resampled law, including the zero mode. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Seed Method

variable {j : ℕ}

private def ramp (y : UnitTorus) (R ρ : ℝ) : FieldSample :=
  ⟨fun x => ↑(max (0:ℝ) (min 1 ((R+ρ-dist x y)/ρ))),by fun_prop⟩

private def copyReal : C(ℂ,ℂ) := ⟨fun z => z.re,by fun_prop⟩

def splice (y : UnitTorus) (R ρ : ℝ) (u : Tape j) : Tape j :=
  fun l => ramp y R ρ * copyReal.comp (u l)

theorem measurable_splice (y : UnitTorus) (R ρ : ℝ) :
    Measurable (splice (j := j) y R ρ) := by
  letI : BorelSpace FieldSample := ⟨rfl⟩
  apply measurable_pi_lambda
  intro l
  have hc : Continuous (fun x : FieldSample => ramp y R ρ * copyReal.comp x) :=
    continuous_const.mul (ContinuousMap.continuous_postcomp copyReal)
  exact hc.measurable.comp (measurable_pi_apply l)

theorem splice_inner {ρ R : ℝ} (hρ : 0 < ρ) {y : UnitTorus} (u : Tape j) (l : Fin (j+2))
    (x : UnitTorus) (hx : x ∈ Metric.closedBall y R) :
    (u l x).re = (splice y R ρ u l x).re := by
  have he : 1 ≤ (R+ρ-dist x y)/ρ :=
    (le_div_iff₀ hρ).mpr (by rw [Metric.mem_closedBall] at hx; linarith)
  simp [splice,ramp,copyReal,min_eq_left he]

theorem splice_congr {ρ R : ℝ} (hρ : 0 < ρ) {y : UnitTorus} {u v : Tape j}
    (h : ∀ l, ∀ x ∈ Metric.closedBall y (R+ρ), (u l x).re = (v l x).re) :
    splice y R ρ u = splice y R ρ v := by
  funext l
  ext x : 1
  by_cases hx : x ∈ Metric.closedBall y (R+ρ)
  · simp [splice,copyReal,h l x hx]
  · have hs : min 1 ((R+ρ-dist x y)/ρ) ≤ 0 := (min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (le_of_not_ge (mt Metric.mem_closedBall.mpr hx))) hρ.le)
    simp [splice,ramp,max_eq_left hs]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {t ρ D R M E : ℝ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

def tapePatches (hj : j < r.k) (hρ : 0 < ρ) (hd : R+ρ+m.padding φ i r j ≤ D)
    (ψ : C(UnitTorus × UnitTorus,ℝ)) (U : Tape j → UnitTorusOperator)
    (hu : ∀ f, Measurable (fun z => U z f))
    (he : ∀ z, V z = U (m.data W φ i r j z))
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (ha : ∀ (a : PhysicalCoarseCell ρ ψ) u,
      |physicalFullKernelCellPairing ht U ψ a.source u| ≤ a.weight*M)
    (hl : ∀ (a : PhysicalCoarseCell ρ ψ) (u v : Tape j),
      (∀ l, ∀ x ∈ Metric.closedBall a.centre R, (u l x).re = (v l x).re) →
      |physicalFullKernelCellPairing ht U ψ a.source u -
        physicalFullKernelCellPairing ht U ψ a.source v| ≤ a.weight*E) :
    Patches (supply P) V ht ψ ρ D M E where
  measurable f := by
    simp_rw [he]
    exact (hu f).comp (m.data_measurable W φ i r j)
  read a z := physicalFullKernelCellPairing ht U ψ a.source
    (splice a.centre R ρ (m.data W φ i r j z))
  observed a := (measurable_physicalFullKernelCellPairing ht U hu ψ a.source).comp
    ((measurable_splice _ _ _).comp (m.data_measurable W φ i r j))
  size := hM
  small := hE
  amplitude a _ := ha a _
  error a z := by
    have H := hl a (m.data W φ i r j z) _
      (splice_inner hρ (y := a.centre) (R := R) (m.data W φ i r j z))
    unfold physicalFullKernelCellPairing at H ⊢
    rw [he z]
    exact H
  independent := by
    intro I _ K _ a hh
    let A (b : I) := ⋃ k, Metric.closedBall (a b k).centre (R+ρ)
    let T (b : I) := ⋃ k, Metric.closedBall (a b k).centre D
    let X (b : I) (u : Tape j) := ∑ k, physicalFullKernelCellPairing ht U ψ (a b k).source
      (splice (a b k).centre R ρ u)
    refine separated_groups W φ i m r j hj A T (fun _ =>
      isCompact_iUnion fun _ => Metric.isClosed_closedBall.isCompact) ?_ hh X ?_ ?_
    · intro b x hx y hy
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨k,Metric.mem_closedBall.mpr ?_⟩
      exact (dist_triangle y x _).trans ((add_le_add (Metric.mem_closedBall.mp hy)
        (Metric.mem_closedBall.mp hk)).trans ((add_comm _ _).le.trans hd))
    · intro b
      exact Finset.measurable_sum _ fun k _ =>
        (measurable_physicalFullKernelCellPairing ht U hu ψ (a b k).source).comp
          (measurable_splice _ _ _)
    · intro b u v huv
      unfold X
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [splice_congr hρ (R := R) (y := (a b k).centre)
        (u := u) (v := v) (fun l x hx => huv l x (Set.mem_iUnion.mpr ⟨k,hx⟩))]

end Critical.Shield.Alarm
