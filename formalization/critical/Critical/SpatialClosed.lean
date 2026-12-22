import Critical.SpatialLast

/-! No assumption on the mean after the terminal insertion is needed.
The exceptional indices of that face inherit their bound from the
previous closed arc, up to a fixed number of the largest dyadic radii. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}
open ShortTest ShortTest.ShortAt
variable {c R : ℝ} {a₀ : RealAxis.HeatSymbol} {U V : UnitTorusOperator}
  {y y' : Contact Z β}

variable {γ J : ℝ}

structure Preceding (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (A : ℝ) : Prop where
  positive : 0 < a.r.k
  trusted : Method.priorSafe a P a.r.k
  closed : Method.BeforeCap P A a

theorem Preceding.reach (h : Preceding a P A) (hf : Face a t j) (hK : 1 ≤ K)
    (hh : ∀ i < a.r.k, t ∈ a.r.arc i → Method.priorSafe a P i →
      Method.nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) i t →
      Rare a W₀ i t b γ d K H) :
    Rare a W₀ j t b γ d K (H+⌈3*K⌉₊) := by
  have he (i : ℕ) (hi : i < a.r.k) (ht : t ∈ a.r.arc i) :
      Rare a W₀ i t b γ d K H := by
    have hu : Method.priorSafe a P i := fun l hl => h.trusted l (hl.trans hi)
    have hc := h.closed i hi hu
    exact hh i hi ht hu ⟨fun l hl => h.closed l (hl.trans hi)
        (fun k hk => hu k (hk.trans hl)),fun u hv _ => hc u hv,
      (hc t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  rcases hf.bound.eq_or_lt with h₀|h₀
  swap
  · exact (he j h₀ hf.inside).pad
  have ht := hf.inside
  rw [h₀,a.r.last_arc,Set.mem_singleton_iff] at ht
  have hp := h.positive
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [h₀,hl]
  refine (he l (by omega) ?_).up hK ?_
  · rw [ht,hl]
    exact a.r.arc_right l
  rw [ht,Mesh.logPoint,min_self,hl,two_mul,Real.exp_add,
    Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),Real.mul_self_sqrt (a.r.pos _).le]

theorem ScarceAt.closed (h : ScarceAt W₀ φ m L B J A) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ᶠ M : ℝ in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a →
      Preceding a P A → ∀ {j : ℕ} {t : ℝ}, Face a t j → Checked a P κ K t j := by
  obtain ⟨ξ,D,hi,hD,hT⟩ := top_heat (Space Ω) q.beta (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨γ,hγ,hs⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hH⟩ := hs (o.κ/6) o.γ p.d p.K (div_pos o.hk (by norm_num))
    o.hγ ho p.positive p.unit p.large
  let H' := H + (⌈3*p.K⌉₊:ℝ)
  refine ⟨o.κ,cellCost o q D ξ H',o.hk,cellCost_nn o q hD ξ H',?_⟩
  filter_upwards [hH,modest o q ξ H',face_large q.beta] with M hm hr hsm
  intro a he ha hcov j t hf
  rw [← he] at hr hsm
  obtain ⟨G,hG,h⟩ := record_channel ha hf hsm
  obtain ⟨E,hE,hp',he'⟩ := hcov.reach hf p.large (fun i hi ht =>
    hm he ha (j := i) (t := t) ⟨hi.le,ht⟩)
  have ht := small_at ha hf hsm
  obtain ⟨y,hy⟩ := frozen_exists ha hf
  obtain ⟨G',hG',_,hG''⟩ := ha.origin.represent j
  refine ⟨y,E,hE,hp',hy,ht,fun z =>
    (o.green ht hG' y z (hy.symbol.trans hG'') hy.time (hy.ready z)).1,?_⟩
  intro z hz
  have hu := h.cell_test p hr hi.le hD (he' z hz) hy hT
  rw [hy.symbol] at hu
  exact hu

end Critical.Shield.Spatial
