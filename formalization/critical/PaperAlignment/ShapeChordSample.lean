import PaperAlignment.ShapeChordTest
import Critical.MeterChord

/-! A common affine version at fixed cutoff. Equality with the prescribed
version is asserted almost surely for each parameter and for each given
countable family, without interchanging an uncountable quantifier. -/
noncomputable section
namespace Critical.Shape
open Filter MeasureTheory Set PAM4D FixedMass TwoLoop.Return.FinitePart
open scoped Topology FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000
variable (φ ψ : UnitTorusMollifier) {ε h : ℝ} (hε : 0 < ε) (hh : h ∈ Icc (0:ℝ) 1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

local notation "Field" => C(UnitTorus, ℂ)

def shapeNoise (ε h : ℝ) (ω : Ω) : Field :=
  φ.sample W ε ω + h • (ψ.sample W ε ω - φ.sample W ε ω)

include hε in
theorem sample_segment :
    ∀ᵐ ω ∂P, (segment φ ψ h hh).sample W ε ω = shapeNoise φ ψ W ε h ω := by
  let m := segment φ ψ h hh
  have he (x : UnitTorus) : ∀ᵐ ω ∂P, m.sample W ε ω x =
      ((1-h) • φ.sample W ε ω + h • ψ.sample W ε ω) x := by
    have hu := whiteNoise_ae_evaluate_add W ((1-h) • shapeProbe φ hε x) (h • shapeProbe ψ hε x)
    rw [← probe_segment φ ψ hε hh x] at hu
    filter_upwards [hu,whiteNoise_ae_evaluate_real_smul W (1-h) (shapeProbe φ hε x),
      whiteNoise_ae_evaluate_real_smul W h (shapeProbe ψ hε x),m.sample_ae W hε x,
      φ.sample_ae W hε x,ψ.sample_ae W hε x] with z hz h₁ h₂ h₃ h₄ h₅
    rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.smul_apply,h₃,h₄,h₅,
      Complex.real_smul,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (hz.symm.trans (congrArg₂ (·+·) h₁.symm h₂.symm))
  filter_upwards [ae_all_iff.mpr (fun k => he (TopologicalSpace.denseSeq UnitTorus k))]
    with ω hw
  have ha := ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
    (m.sample W ε ω).continuous ((1-h) • φ.sample W ε ω + h • ψ.sample W ε ω).continuous
    (funext hw))
  refine ha.trans ?_
  rw [shapeNoise,sub_smul,one_smul,smul_sub]
  abel

theorem affine_chord {θ a b : ℕ → ℝ} {v : ℝ} (hc : Shield.Chord θ a b h v) (ω : Ω) :
    Shield.Chord θ (fun k => shapeNoise φ ψ W ε (a k) ω)
      (fun k => shapeNoise φ ψ W ε (b k) ω) (shapeNoise φ ψ W ε h ω)
      (v • (ψ.sample W ε ω - φ.sample W ε ω)) := by
  let X := φ.sample W ε ω
  let Y := ψ.sample W ε ω - X
  refine ⟨hc.ne,tendsto_const_nhds.add (hc.fst.smul tendsto_const_nhds),
    tendsto_const_nhds.add (hc.snd.smul tendsto_const_nhds),?_⟩
  apply (hc.vel.smul (tendsto_const_nhds (x := Y))).congr
  intro k
  rw [shapeNoise,shapeNoise,add_sub_add_left_eq_sub,← sub_smul,smul_assoc]

include hε in
theorem sample_chord {θ a b : ℕ → ℝ} {v : ℝ} (ha : ∀ k, a k ∈ Icc (0:ℝ) 1)
    (hb : ∀ k, b k ∈ Icc (0:ℝ) 1) (hc : Shield.Chord θ a b h v) :
    ∀ᵐ ω ∂P, Shield.Chord θ (fun k => (segment φ ψ (a k) (ha k)).sample W ε ω)
      (fun k => (segment φ ψ (b k) (hb k)).sample W ε ω)
      ((segment φ ψ h hh).sample W ε ω) (v • (ψ.sample W ε ω - φ.sample W ε ω)) := by
  filter_upwards [sample_segment φ ψ hε hh W,ae_all_iff.mpr fun k => sample_segment φ ψ hε (ha k) W,
    ae_all_iff.mpr fun k => sample_segment φ ψ hε (hb k) W] with ω h₁ h₂ h₃
  simp_rw [h₁,h₂,h₃]
  exact affine_chord φ ψ W hc ω

end Critical.Shape
end