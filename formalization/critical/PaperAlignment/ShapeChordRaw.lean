import PaperAlignment.ShapeChordSample
import PaperAlignment.ShapeChordSlots
import Critical.MeterInitialJet

/-! Initial chords with varying coupling, bare mass and mollifier at
one fixed length. Here gamma is the coupling, not its square. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 600000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return
open Ward Shield.RollingNoise.Six
open Set

variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {B C γ ℓ t s : ℝ} {E : Set Ω} {δ : ℝ} {y : Contact Ω δ}

open Critical.Shape Shield Shield.Method.Vary.Gauge
local notation "Field" => C(UnitTorus, ℂ)
open TwoLoop.Return.FinitePart
variable {θ a b c d g k : ℕ → ℝ} {h v u r p q : ℝ}

private theorem weighted {x x' : ℕ → Field} {f f' : Field}
    (hg : Chord θ g k u r) (hx : Chord θ x x' f f') :
    Chord θ (fun n => g n • x n) (fun n => k n • x' n) (u • f) (r • f + u • f') := by
  refine ⟨hg.ne,hg.fst.smul hx.fst,hg.snd.smul hx.snd,?_⟩
  apply ((hg.vel.smul hx.fst).add (hg.snd.smul hx.vel)).congr
  intro n
  rw [smul_assoc,smul_comm (k n),← smul_add,sub_smul,smul_sub,sub_add_sub_cancel]

private theorem bare_chord {x x' : ℕ → Field} {f f' : Field}
    (hc : Chord θ c d p q) (hx : Chord θ x x' f f') :
    Chord θ (fun n => bare (c n) (x n)) (fun n => bare (d n) (x' n)) (bare p f)
      (multiplication (q • (1:Field) - f')) := by
  have he : Chord θ (fun n => (c n-1) • (1:Field) - x n)
      (fun n => (d n-1) • (1:Field) - x' n) ((p-1) • (1:Field) - f) (q • (1:Field) - f') := by
    refine ⟨hc.ne,((hc.fst.sub_const 1).smul tendsto_const_nhds).sub hx.fst,
      ((hc.snd.sub_const 1).smul tendsto_const_nhds).sub hx.snd,?_⟩
    apply ((hc.vel.smul (tendsto_const_nhds (x := (1:Field)))).sub hx.vel).congr
    intro n
    rw [sub_sub_sub_comm,← sub_smul,sub_sub_sub_cancel_right,smul_assoc,← smul_sub]
  exact he.map multiplication.hasStrictFDerivAt

theorem initial_shape_chord (hh : h ∈ Icc (0:ℝ) 1) (ha : ∀ l, a l ∈ Icc (0:ℝ) 1)
    (hb : ∀ l, b l ∈ Icc (0:ℝ) 1) (hd : Chord θ a b h v)
    (hc : Chord θ c d p q) (hg : Chord θ g k u r) :
    ∀ᵐ z ∂(P:Measure Ω),
    Chord θ (fun l => bare (c l) (g l • (segment φ ψ (a l) (ha l)).sample W i.ε z))
      (fun l => bare (d l) (k l • (segment φ ψ (b l) (hb l)).sample W i.ε z))
      (bare p (u • (segment φ ψ h hh).sample W i.ε z))
      (multiplication (q • (1:Field) - r • (segment φ ψ h hh).sample W i.ε z)
        - v • shapeSource φ ψ W i u z) := by
  filter_upwards [sample_chord φ ψ i.positive hh W ha hb hd] with z hz
  have hs (ρ : UnitTorusMollifier) :
      u • multiplication (ρ.sample W i.ε z) = freeNoise ρ W i u z := by
    rw [← one_smul ℂ (multiplication _),← smul_assoc,Complex.real_smul,mul_one]
    rfl
  have h₀ := bare_chord hc (weighted hg hz)
  rw [← sub_sub, map_sub,smul_comm u v,map_smul,map_smul,map_sub multiplication (ψ.sample W i.ε z),smul_sub u,hs,hs] at h₀
  exact h₀

end Critical.Trajectory.FirstContact.Outer.Start
end