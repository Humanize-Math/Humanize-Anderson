import Critical.LocalMaskIndep
import FixedMass.PhysicalCoupledGaussianInside

/-! A regional refresh coupling on two independent countable supplies.
The reference trajectory sees the first supply everywhere. A second
trajectory replaces its restriction to the prescribed ball and reruns
the entire algorithm. Both finite input tapes have the actual law,
including the separately resampled constant mode in the first entry. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

abbrev Twin (Ω : Type) := (ℕ → Ω) × (ℕ → Ω)

abbrev twin (P : ProbabilityMeasure Ω) :=
  (Seed.product P : Measure (ℕ → Ω)).prod (Seed.product P : Measure (ℕ → Ω))

def probeAt : ℕ → UnitTorusMollifier
  | 0 => φ
  | _+1 => m.d.φ

def scaleAt : ℕ → ℝ
  | 0 => i.ε
  | k+1 => Real.sqrt (r.t (k+1))

theorem scaleAt_pos (k : ℕ) : 0 < scaleAt i r k := by
  cases k
  · exact i.positive
  · exact Real.sqrt_pos.mpr (r.pos _)

theorem scaleAt_bound (hj : j < r.k) (k : Fin (j+2)) :
    scaleAt i r k.val * (m.probeAt φ k.val).radius ≤ m.padding φ i r j := by
  rcases k with ⟨k,hk⟩
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    exact (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (r.increasing (show k+1 ≤ j+1 by omega) hj))
      m.d.φ.radius_nonneg).trans (le_max_right _ _)

def raw (ω : ℕ → Ω) : Tape j := fun b =>
  (m.probeAt φ b.val).sample W (scaleAt i r b.val) (ω b.val)

theorem raw_measurable : Measurable (m.raw W φ i r j) :=
  measurable_pi_lambda _ fun _ =>
    (UnitTorusMollifier.measurable_sample _ _ _).comp (measurable_pi_apply _)

variable {A : Set UnitTorus} (hA : MeasurableSet A)

def mixed (p : Twin Ω) : Tape j := fun b =>
  (m.probeAt φ b.val).sample (regionalResampledWhiteNoise W W Aᶜ hA.compl)
    (scaleAt i r b.val) (p.1 b.val,p.2 b.val)

theorem mixed_measurable : Measurable (m.mixed W φ i r j hA) :=
  measurable_pi_lambda _ fun b =>
    (UnitTorusMollifier.measurable_sample _ _ _).comp
      (((measurable_pi_apply b.val).comp measurable_fst).prodMk
        ((measurable_pi_apply b.val).comp measurable_snd))

private theorem entry_law (k : ℕ) :
    (supply P).map (m.entry W φ i r k) =
      (P : Measure Ω).map ((m.probeAt φ k).sample W (scaleAt i r k)) := by
  cases k with
  | zero => exact m.entry_law_zero W φ i r
  | succ k => exact m.entry_law_succ W φ i r k

private theorem tape_law {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {f : Fin (j+2) → Ξ → FieldSample}
    (hm : ∀ b, Measurable (f b)) (hi : iIndepFun f μ)
    (hl : ∀ b, μ.map (f b) = (P : Measure Ω).map
      ((m.probeAt φ b.val).sample W (scaleAt i r b.val))) :
    μ.map (fun x b => f b x) = (supply P).map (m.data W φ i r j) := by
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun b => (hm b).aemeasurable)).mp hi
  have hd := (iIndepFun_iff_map_fun_eq_pi_map
    (fun b : Fin (j+2) => (m.entry_measurable W φ i r b.val).aemeasurable)).mp
      (m.independent_entries W φ i r j)
  exact he.trans ((congrArg Measure.pi
    (funext fun b => (hl b).trans (m.entry_law W φ i r b.val).symm)).trans hd.symm)

theorem raw_law : (Seed.product P : Measure (ℕ → Ω)).map (m.raw W φ i r j) =
    (supply P).map (m.data W φ i r j) := by
  let f (b : Fin (j+2)) (ω : ℕ → Ω) := ω b.val
  let g (b : Fin (j+2)) := (m.probeAt φ b.val).sample W (scaleAt i r b.val)
  have hg (b) : Measurable (g b) := UnitTorusMollifier.measurable_sample _ _ _
  have hf : iIndepFun f (Seed.product P : Measure (ℕ → Ω)) :=
    (Seed.projections_independent P).precomp Fin.val_injective
  refine m.tape_law W φ i r j (f := fun b => g b ∘ f b)
    (fun b => (hg b).comp (measurable_pi_apply b.val)) (hf.comp g hg) ?_
  intro b
  rw [← Measure.map_map (hg b) (Seed.projection P b.val).measurable,
    (Seed.projection P b.val).map_eq]

theorem paired (P : ProbabilityMeasure Ω) (k : ℕ) :
    MeasurePreserving (fun p : Twin Ω => (p.1 k,p.2 k))
      (twin P) ((P : Measure Ω).prod (P : Measure Ω)) :=
  (Seed.projection P k).prod (Seed.projection P k)

theorem mixed_law : (twin P).map (m.mixed W φ i r j hA) =
    (supply P).map (m.data W φ i r j) := by
  let f (b : Fin (j+2)) (ω : ℕ → Ω) := ω b.val
  let q (b : Fin (j+2)) (p : Twin Ω) := (f b p.1,f b p.2)
  let g (b : Fin (j+2)) := (m.probeAt φ b.val).sample
    (regionalResampledWhiteNoise W W Aᶜ hA.compl) (scaleAt i r b.val)
  have hg (b) : Measurable (g b) := UnitTorusMollifier.measurable_sample _ _ _
  have hf : iIndepFun f (Seed.product P : Measure (ℕ → Ω)) :=
    (Seed.projections_independent P).precomp Fin.val_injective
  have hq : iIndepFun q (twin P) := iIndepFun_prodIndependentSources
    (f := f) (g := f) (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _) hf hf
  refine m.tape_law W φ i r j (f := fun b => g b ∘ q b)
    (fun b => (hg b).comp (paired P b.val).measurable) (hq.comp g hg) ?_
  intro b
  rw [← Measure.map_map (hg b) (paired P b.val).measurable,(paired P b.val).map_eq]
  exact (m.probeAt φ b.val).law_sample_after_outsideResampling W W
    (scaleAt_pos i r _) _ hA.compl

end Method
end Critical.Shield
