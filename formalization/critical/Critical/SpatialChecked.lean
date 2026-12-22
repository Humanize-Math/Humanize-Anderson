import Critical.SpatialLevels

/-! Selection of the actual inverses at the prescribed mesh faces,
with one measurable exceptional set for the finite list. -/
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

variable {k : ℕ} {J : ℝ}

def Covered (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (A : ℝ) :=
  Method.priorSafe a P a.r.k ∧ Method.withinCap a P (A*a.i.variance) (a.r.k+1)

theorem Covered.near (h : Covered a P A) (hf : Face a t j) :
    Method.nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) j t :=
  ⟨fun i hi => h.2 i (by have := hf.bound; omega),
   fun u hu _ => h.2 j (Nat.lt_succ_of_le hf.bound) u hu,
   (h.2 j (Nat.lt_succ_of_le hf.bound) t hf.inside).le.trans
    (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem frozen_exists (h : Method.AdmissibleRecord W₀ φ q m L B J a)
    (hf : Face a t j) : ∃ y : Contact (Space Ω) β, Frozen a j (Real.exp t) y := by
  obtain ⟨hp,hd⟩ := record_schedule h
  obtain ⟨hv,hr,_⟩ := face_times hf
  obtain ⟨y,hy⟩ := retain h.origin hd hf.bound (Real.exp_pos _)
    ((a.r.first j hf.bound).trans hv) hr le_rfl
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hp.one))
  have he : lastAt a.r j (Real.exp t^2) = j :=
    le_antisymm (last_le _ _ _) (Nat.le_findGreatest le_rfl hv)
  rw [he] at hy
  exact ⟨y,hy⟩

theorem small_at (h : Method.AdmissibleRecord W₀ φ q m L B J a)
    (hf : Face a t j) (hs : Small (2*Real.exp (-β*(a.i.length/2)))) :
    Small (Real.exp t) := by
  obtain ⟨_,_,hh⟩ := record_channel h hf hs
  exact hh.small.shrink hh.pos (by linarith only [hh.pos])

def Checked (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (κ K t : ℝ) (j : ℕ) :=
  ∃ (y : Contact (Space Ω) β) (E : Set (Space Ω)), MeasurableSet E ∧
    (Method.supply P).real E ≤ Real.exp (-8*a.i.length) ∧ Frozen a j (Real.exp t) y ∧
    Small (Real.exp t) ∧ (∀ z, y.WeightedGreen (Real.exp t) κ z) ∧
    ∀ z ∉ E, CellTest a.a (y.G z) a.τ (Real.exp t) (1/8) K

theorem CellControl.checked (h : CellControl W₀ φ m L B J A (1/8)) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ᶠ M : ℝ in atTop,
      ∀ {a : Course (Space Ω) m}, a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a →
      Covered a P A → ∀ {j : ℕ} {t : ℝ}, Face a t j → Checked a P κ K t j := by
  obtain ⟨K,hK,hc⟩ := h
  obtain ⟨o⟩ := optics (Space Ω) q.beta
  refine ⟨o.κ,K,o.hk,hK,?_⟩
  filter_upwards [hc,face_large q.beta] with M hm hs
  intro a he ha hcov j t hf
  rw [← he] at hs
  have ht := small_at ha hf hs
  obtain ⟨y,hy⟩ := frozen_exists ha hf
  obtain ⟨G,hG,_,hG'⟩ := ha.origin.represent j
  obtain ⟨E,hE,hp,hh⟩ := hm he ha hf
    (fun i hi => hcov.1 i (hi.trans_le hf.bound)) (hcov.near hf)
  rw [← he] at hp
  refine ⟨y,E,hE,hp,hy,ht,fun z =>
    (o.green ht hG y z (hy.symbol.trans hG') hy.time (hy.ready z)).1,?_⟩
  intro z hz
  have hu := hh z hz y hy.symbol hy.phase hy.time
  rw [hy.symbol] at hu
  exact hu

end Critical.Shield.Spatial
