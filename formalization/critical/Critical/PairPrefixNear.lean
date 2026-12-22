import Critical.PairPrefixPrices
import Critical.PairPrefixScalar

/-! No assumption after the current observation is used to pay for
the propagation of the second cumulant. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance pairPrefixNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {i j : ℕ} {u x y g A : ℝ}

theorem nearCap.restrict_earlier (h : nearCap a P A g j y)
    (hi : i ≤ j) (hx : x ∈ a.r.arc i) (hxy : x ≤ y) : nearCap a P A g i x := by
  rcases hi.eq_or_lt with rfl|hi
  · rcases hxy.eq_or_lt with rfl|hxy
    · exact h
    · exact ⟨h.1,fun t ht he => h.2.1 t ht (he.trans hxy),
        (h.2.1 x hx hxy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
  · exact ⟨fun j hj => h.1 j (hj.trans hi),fun t ht _ => h.1 i hi t ht,
      (h.1 i hi x hx).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem full_arc (hj : j ≤ b.j) (hx : x ∈ b.p.r.arc j) :
    x ∈ Icc ((full b).logRadius j) ((full b).logRadius (j+1)) := by
  have hh := hj.trans_lt b.inside
  rw [Mesh.arc,Mesh.logPoint,Mesh.logPoint,min_eq_left hh.le,min_eq_left hh] at hx
  exact hx

def closeCap (b : Visit (law P : Measure (Space Ω)) scope) (rates : Contact.Rates)
    (φ : UnitTorusMollifier) (J y : ℝ) : Prop :=
  let g := coupling b.p.i.strength b.p.i.ε
  nearCap b.p P (rates.height φ β J*g^2) g b.j y

theorem MeanControl.pre_advance (h : MeanControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) :
    ∀ᶠ N in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {b : Visit (law P : Measure (Space Ω)) s}, b.p.i.length = N →
      AdmissibleRecord W φ q m L B J b.p → priorSafe b.p P b.j →
      ∀ y ∈ b.p.r.arc b.j, closeCap b rates φ J y →
      (full b).Advance (tiny N^760) (tiny N^1800) y := by
  obtain ⟨K,hK,hs⟩ := Track.advance_costs W φ m (L+1) B hm e.strength e.top hu e.rate
  filter_upwards [hs,h K hK] with N he hn
  intro s b hb ha hp y hy hc
  refine he (full b) ha.origin hb y (full_arc le_rfl hy).1 ?_
  intro i hi x hx hxy
  have hi' : i ≤ b.j := hi
  have hx' := scan_arc hi' hx
  unfold closeCap at hc
  dsimp only at hc
  have hf := (hn b.p hb ha i (hi'.trans b.inside.le) x hx'
    (hc.restrict_earlier hi' hx' hxy) (fun j hj => hp j (hj.trans_le hi'))).2
  rw [PeelPoints,track_field (full b) ha.origin hi hx] at hf
  exact hf

theorem inv_le_pair {i : Cutoff} (h : Record.Corridor N i) :
    N⁻¹ ≤ (coupling i.strength i.ε)^2 := by
  let g := coupling i.strength i.ε
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have hn := i.length_pos.trans_eq h.length
  have h₀ : 2 ≤ 2*Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have h₁ : i.y = 2*Real.pi^2*(g⁻¹)^2 := i.reciprocal
  have hh : (g^2)⁻¹ ≤ N := by
    rw [← inv_pow]
    linarith only [h.upper,h₁,mul_le_mul_of_nonneg_right h₀ (sq_nonneg g⁻¹)]
  exact (inv_le_comm₀ hn (sq_pos_of_pos hg)).mpr hh

end Critical.Shield.Method
