import PaperAlignment.ShapePolygon

/-! Building the determinant-adjusted endpoint and finite comparison
from summably small changes along the mesh. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

open VaryEndpoint

def Transport (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ) : Prop :=
  ∀ m : ℝ, ∃ (a : ℕ → Mesh) (v e d : ℕ → ℝ) (C : ℝ),
    Tendsto (fun n => ((a n).p 0).i) atTop (Cutoff.approach u) ∧
    (∀ n, (a n).c 0 = atMass φ W ((a n).p 0).i m) ∧
    (∀ n, (a n).Pieces φ ψ W (v n) (e n) (d n)) ∧
    Tendsto (fun n => (a n).steps*v n) atTop (𝓝 0) ∧
    Tendsto (fun n => (a n).steps*e n) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (a n).steps*d n ≤ C / ((a n).p 0).i.length)

variable {u : ℝ}

theorem Transport.comparison (h : Transport φ ψ W u) :
    Comparison φ ψ W u (u+correction φ-correction ψ) := by
  intro m
  obtain ⟨a,v,e,d,C,hi,hc,hp,hv,he,hd⟩ := h m
  let f (n : ℕ) := (a n).p (a n).steps
  let i (n : ℕ) := ((a n).p 0).i
  let c (n : ℕ) := (a n).c (a n).steps
  have hε (n : ℕ) : (f n).i.ε = (i n).ε := (a n).same _
  have hx (n : ℕ) : (f n).i.length = (i n).length := by rw [Cutoff.length,hε,Cutoff.length]
  obtain ⟨hε',hu⟩ := Cutoff.tendsto_iff.mp hi
  refine ⟨i,f,c,hi,⟨hε'.congr' (.of_forall fun n => (hε n).symm),
    .of_forall fun n => (f n).symm,⟨C,?_⟩,?_⟩,?_⟩
  · filter_upwards [hd] with n hn
    rw [hx]
    exact fun l j => ((hp n).kinetic l j).trans hn
  · have hs : Tendsto (fun n => error (u+correction φ-correction ψ) (f n).i (f n).G -
        Cutoff.error u (i n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hp n).shift u) he
    have hh := hs.add hu
    rw [zero_add] at hh
    exact hh.congr' (.of_forall fun n => sub_add_cancel _ _)
  · refine squeeze_zero (fun n => Paper.BL.nonneg _ _) ?_ hv
    intro n
    have H := (hp n).law_bound
    rw [hc n] at H
    exact H

theorem Transport.align {u : ℝ} {ν ρ : ℝ → ℝ → Law}
    (h : Transport φ ψ W u) (hν : ∀ t, KernelFamily φ W t (ν t))
    (hρ : ∀ t, KernelFamily ψ W t (ρ t))
    (hl : Limit ψ W (u+correction φ-correction ψ) (ρ (u+correction φ-correction ψ))) :
    ν u = ρ (u+correction φ-correction ψ) :=
  compare hν hρ hl h.comparison

end Critical.Shape
