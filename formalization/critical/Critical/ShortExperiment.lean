import Critical.ContactShift
import Critical.NodeReadout
import Critical.LocalExpansion

/-! The short test at an actual record, with the same screened
layers that are used for reading the mass. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory ShortTest
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (h : Available W φ d q m p B) (hv : RecordValid d q p)
  (ha : RecordBound W φ d q m p B)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))
  (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β)


def shortLimits : Trajectory.Chart.BandLimits (6*d.s.β) where
  C := q.setup.C
  β := d.s.β
  D := max (4+3*q.setup.C*Real.exp 2+q.setup.C) (3*q.setup.C+2*Wegner.constant*q.setup.C)
  a := d.s.β
  large := q.setup.large
  positive := q.beta
  tail := q.beta
  exponent := by linarith only [q.short]
  room := le_of_eq (by ring)
  bound := ⟨le_max_left _ _,le_max_right _ _⟩

def experiment : Record.Band φ (Seed.copy W 0) (scale j)
    (shortLimits d q).D (6*d.s.β) d.s.β where
  L := L
  p := p
  C := q.setup.C
  β := d.s.β
  layers := recordedLayers W φ d q m p h.layers hv ha (h.aux hv) h.range.grid.fits r
  hC := q.setup.large
  hβ := q.beta
  ha := q.beta
  ha' := (shortLimits d q).exponent
  hξ := (shortLimits d q).room
  hB := (shortLimits d q).bound
  param := hp

local notation "e₀" => experiment W φ d q m p h hv ha r hp

theorem experiment_count : ((e₀).layers.k:ℝ) ≤ q.setup.loss.K*scale j := r.count

theorem experiment_sites (hb : 10*d.s.β ≤ 1) :
    ∀ i < (e₀).layers.k, ∀ t ∈ Set.Icc (0:ℝ) 1,
      q.setup.loss.Local (PositiveEnd.sigma e₀) (e₀).β (scale j) ((e₀).layers.layer i).t
        (traceMean (law P : Measure (Space Ω))
          ((((e₀).layers.layer i).layer (law P : Measure (Space Ω))).level.Y (scale j)))
        (siteMean (law P : Measure (Space Ω)) ((e₀).layers.inverse (PositiveEnd.sigma e₀) i)) t := by
  let z := m.earlier_tests W φ ha (h.aux hv) h.range.grid.fits h.layers.1.good.2.1.1 r
  have hn := scale_pos j
  have hu : Real.exp (-20*d.s.β*scale j) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) q.beta.le) hn.le)
  have hc : (Real.exp (-20*d.s.β*scale j))⁻¹^2 ≤ Real.exp (4*scale j) := by
    rw [← Real.exp_neg,← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hb hn.le]
  have he : r.t r.k ≤ Real.exp (-d.s.β*scale j)^2 := by
    rw [r.stop,sq,← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  exact z.prefix_sites h.layers.1 h.layers.2 (principal_of_valid d q p hv)
    (point_mass p.size.length p.mass) hv.2 _ (Seed.physical φ (Seed.copy W 0) p)
    (Real.exp_pos _) hu hc le_rfl le_rfl he

end Critical.Shield.Method
