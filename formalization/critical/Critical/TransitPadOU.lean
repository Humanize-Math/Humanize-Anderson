import Critical.TransitPadTape

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance transitPadOUFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {n : ℕ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Channel Local
open Metric

namespace Pad

local instance TransitPadOUSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance TransitPadOUBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {m : ℕ} (h : m ≤ n)

variable {Γ I : Type} [MeasurableSpace Γ] {A : ℝ}
  {a : Fin (n+1) → Channel}
def next : m+1 ≤ n+1 := Nat.succ_le_succ h
local notation "up₀" => (next h)


def increase (d : Raw.Readings (short (next h) a) Γ I A) : Raw.Readings a Γ I A where
  G i t z := d.G i t (tape up₀ a z)
  measured i := (d.measured i).comp (measurable_fst.prodMk
    ((tape up₀ a).continuous.measurable.comp measurable_snd))
  bound i t _ := d.bound i t _

variable (d : Raw.Readings (short (next h) a) Γ I A) (g : GridPairs Γ I A)
local notation "d₁" => (increase h (a:=a) d)
local notation "lg₀" => (g.stencil n)
local notation "sm₀" => (g.stencil m)

def takeTape (a : Fin (n+1) → Channel) (z : Raw.Tape a) : Raw.Tape (short up₀ a) := tape up₀ a z

theorem conditional (i : I) (t : Γ) (z : Raw.Tape a) :
    (d₁).F W lg₀ i t z = d.F W sm₀ i t (takeTape h a z) := by
  unfold takeTape Raw.Readings.F Conditional.center
  apply congrArg₂ (· - ·)
  · apply integral_congr_ae
    filter_upwards [local_field W h (x := g.center i t) (g.width i) (g.level i) a] with ω hω
    change d.G i t (tape up₀ a (z+(Raw.full W a ω-Raw.localField W a (region n (g.level i) (g.center i t) (g.width i)) ω))) = _
    rw [map_add,map_sub,tape_full,hω]
    rfl
  · rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem localY (i : I) (t : Γ) :
    ((d₁).motion W lg₀).localY t i =ᵐ[ν₀] (d.motion W sm₀).localY t i := by
  filter_upwards [((d₁).realize W lg₀).local_test i t,(d.realize W sm₀).local_test i t,
    local_field W h (x := g.center i t) (g.width i) (g.level i) a] with z h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [conditional W h (a:=a) d g,takeTape]
  exact congrArg (d.F W sm₀ i t) h₃

theorem primitive (i : I) (t : Γ) :
    ∀ᵐ z ∂ν₀, down up₀ (((d₁).motion W lg₀).primitive t i z) =
      (d.motion W sm₀).primitive t i z := by
  refine distinguish (f := fun z => down up₀ (((d₁).motion W lg₀).primitive t i z))
    (g := (d.motion W sm₀).primitive t i) ?_
  intro L
  let V := Raw.localField W a ((lg₀).region i t)
  let V' := Raw.localField W ((short (next h) a)) ((sm₀).region i t)
  have he : ∀ᵐ z ∂ν₀, tape up₀ a (V z) = V' z :=
    local_field W h (x := g.center i t) (g.width i) (g.level i) a
  have hj : (L.comp (down up₀)).adjoint 1 = (down up₀).adjoint (L.adjoint 1) := by
    apply ext_inner_left ℝ
    intro x
    simp only [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply]
  have hi := Raw.integralSample_ae W (a:=a) (X:=V) (j:=(lg₀).region i t)
    (Filter.EventuallyEq.rfl) (F:=(d₁).F W lg₀ i t)
    (((d₁).measured_F W lg₀ i).comp (measurable_const.prodMk measurable_id))
    ((d₁).price W lg₀ i t).1 (L.comp (down up₀))
  have hi' := Raw.integralSample_ae W (a:=(short (next h) a)) (X:=V') (j:=(sm₀).region i t)
    (Filter.EventuallyEq.rfl) (F:=d.F W sm₀ i t)
    ((d.measured_F W sm₀ i).comp (measurable_const.prodMk measurable_id))
    (d.price W sm₀ i t).1 L
  have hh : project ((lg₀).region i t) ((L.comp (down up₀)).adjoint 1) =
      (down up₀).adjoint (project ((sm₀).region i t) (L.adjoint 1)) := by
    rw [hj]
    exact up_project h (x := g.center i t) (g.width i) (g.level i) _
  rw [hh] at hi
  filter_upwards [hi,hi',he,((d₁).realize W lg₀).identity i t,
    (d.realize W sm₀).identity i t] with z h₁ h₂ h₃ h₄ h₅
  refine (congrArg (L.comp (down up₀)) h₄).trans
    (h₁.symm.trans (Eq.trans ?_ (h₂.trans (congrArg L h₅.symm))))
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_fst.ae (sample W up₀ (project ((sm₀).region i t) (L.adjoint 1)))]
    with p hp ht
  simp only [spinPair,conditional W h (a:=a) d g,takeTape,map_sub,map_smul,h₃,hp,ht]

end Pad
end Critical.Tangent.Cylindrical
