import PaperAlignment.BlockEstimate
import Critical.ShortGridTimes

/-! Identification of the two inverses by their defining equations, with
no choice of a particular realization required in these equations. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}

open Reset Method.MeanPath ShortTest ShortTest.ShortAt
variable {κ K : ℝ} {z : Space Ω} {k : ℕ} {Y : ℕ → Contact (Space Ω) β}

def BlockInverses (a : Course (Space Ω) m) (k : ℕ) (w : ℝ)
    (R S : Space Ω → UnitTorusOperator) : Prop :=
  ∀ u, IsDomainInverse (a.a.screened (β*a.N) ((a.pre a.r.k).A u)) (R u) ∧
       IsDomainInverse (a.a.screened (-Real.log (a.N^(1/50:ℝ)*w)) ((a.pre k).A u)) (S u)

theorem Chain.two_inverses (h : Chain a z k w κ K Y) :
    BlockInverses a k w (Y (a.r.k-k)).G (Y 0).G := by
  have hl := h.ladder.level
  have hm := h.start (a.r.k-k) (by omega)
  have he : (Y (a.r.k-k)).s = β*a.N := by
    have ht := hm.time
    rw [radius,if_neg (by omega : a.r.k-k ≠ 0),Real.sq_sqrt (a.r.pos _).le,
      Nat.add_sub_of_le hl.le,a.r.stop,Contact.S,HeatSymbol.time,sq,← Real.exp_add,
      Real.exp_injective.eq_iff] at ht
    linarith only [ht]
  have hs := h.start 0 hl.le
  have hh : (Y 0).s = -Real.log (a.N^(1/50:ℝ)*w) := by
    have ht := hs.time
    simp only [radius,if_true,Contact.S,HeatSymbol.time] at ht
    have hw := mul_pos
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le h.ladder.large) (1/50:ℝ))
      h.ladder.positive
    have hk := (sq_eq_sq₀ (Real.exp_pos _).le hw.le).mp ht
    rw [← hk,Real.log_exp,neg_neg]
  intro u
  constructor
  · have hv := (Y (a.r.k-k)).inverse u
    rw [Contact.T,he,hm.symbol,hm.phase,Nat.add_sub_of_le hl.le] at hv
    exact hv
  · have hv := (Y 0).inverse u
    rw [Contact.T,hh,hs.symbol,hs.phase,Nat.add_zero] at hv
    exact hv

/-- The box and the two cells are quantified after the exceptional set. -/
def BlockTail (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m)
    (w C : ℝ) (p : ℕ) : Prop :=
  ∃ k, Ladder a.r k w ∧
  ∃ R S, BlockInverses a k w R S ∧
  ∃ E : Set (Space Ω), MeasurableSet E ∧ (Method.supply P).real E < (a.N⁻¹)^p ∧
     ∀ z ∉ E, PaperCells a.N w C (R z) (S z)

theorem paper_ladder {J b : ℝ} (ha : Method.AdmissibleRecord W₀ φ q m L B J a)
    (hn : 1 ≤ a.N) (hu : b ≤ 1) (ht : a.N^(1/50:ℝ)*Real.exp (-b*a.N) < Real.exp (-β*a.N)) :
    a.τ ≤ Real.exp (-b*a.N)^2 ∧ ∃ k, Ladder a.r k (Real.exp (-b*a.N)) := by
  obtain ⟨N,p,r,h,ht',hp,hd,hc,hx,hG,rfl⟩ := ha
  obtain ⟨k,l,_,hk,hl⟩ := r.short_both h.hl h.hb hn h.low hu ht
  exact ⟨(r.first k hk.1.le).trans hk.2.1, l,hn,Real.exp_pos _,hl.1,hl.2.1,hl.2.2⟩

end Critical.Shield.Spatial
