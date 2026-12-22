import Critical.RecordChart
import Critical.RecordStationary
import Critical.RecordedReadout

/-!
# Short tests and readout on the chart itself

At scale j both experiments start from the physical operator of the
recorded point. The parameters of that operator, the test index and
the normalized reading are fixed by the same entry in the chart.
The elementary spectral-band thresholds hold uniformly on the box.
-/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000

/-- Fixed estimates used in constructing a band at every dyadic length. -/
structure BandLimits (ξ : ℝ) where
  C : ℝ
  β : ℝ
  D : ℝ
  a : ℝ
  large : 160000 ≤ C
  positive : 0 < β
  tail : 0 < a
  exponent : a ≤ 180
  room : 5*β+a ≤ ξ
  bound : 4 + 3*C*Real.exp 2 + C ≤ D ∧ 3*C+2*Wegner.constant*C ≤ D

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)
  {ξ : ℝ}

/-- The coordinates selected by the prescribed physical mass. -/
def testPoint (i : Cutoff) (a : ℝ) (j : ℕ) : Record.Box :=
  q.record i ((q.plan i).base + i.width*a) j

def band (v : BandLimits ξ) (j : ℕ) (z : Record.Box)
    (layers : (q.point j z).Layers φ W v.C v.β)
    (hp : Record.Parameters φ W (q.point j z) v.β v.a) :
    Record.Band φ W (scale j) v.D ξ v.a where
  L := q.L
  p := q.point j z
  C := v.C
  β := v.β
  layers := layers
  hC := v.large
  hβ := v.positive
  ha := v.tail
  ha' := v.exponent
  hξ := v.room
  hB := v.bound
  param := hp

theorem band_parameters (v : BandLimits ξ) :
    ∀ᶠ j in atTop, ∀ z, Record.Parameters φ W (q.point j z) v.β v.a :=
  (scale_tendsto.eventually (Record.eventual_parameters φ W q.L v.positive v.tail)).mono
    fun _ hj z => hj (q.point _ z)

theorem testPoint_law (i : Cutoff) (a : ℝ) (j : ℕ) :
    (q.point j (q.testPoint i a j)).law φ W =
      lawHomeo ((scheme (q.model φ W) φ W u).coarse j
        ((scheme (q.model φ W) φ W u).data i a j)) :=
  (lawHomeo.apply_symm_apply _).symm

/-- The same chart entry fixes the family member and the law being
probed. No independent choice of a second source point is needed. -/
def Short : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
    ∃ (r C d ξ : ℝ) (v : BandLimits ξ),
      0 < r ∧ 18*r < (q.rate/2)/2 ∧ 0 < d ∧ ∀ᶠ j in atTop,
      ∃ f : ShortTest.Family Record.Box (Real.exp (-r*scale j)) C,
        ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
        ∃ layers : (q.point j z).Layers φ W v.C v.β,
          ∀ hp : Record.Parameters φ W (q.point j z) v.β v.a,
            Nonempty (ShortTest.PhysicalObservation (q.band φ W v j z layers hp)
              (f.translates z) d)

/-- An actual meter on the layers at the selected point. Both the
tail parameter and the readout scale are fixed before the cutoff varies. -/
def Measurements : Prop :=
  ∃ (s : Schedule (q.rate/2)) (r : Rates s.budget) (b : Activation (s := s) r)
    (v : BandLimits r.t), Choice s r ∧
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (m : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 m) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, let z := q.testPoint (i n) (a n) j
      ∃ layers : (q.point j z).Layers φ W v.C v.β,
        ∀ hp : Record.Parameters φ W (q.point j z) v.β v.a,
          ∃ y : Meter r j (q.band φ W v j z layers hp), Observed b y (z.reading (q.M j))

variable {q φ W u}

theorem Short.physical (h : q.Short φ W u) :
    ShortTest.PhysicalExperiments lawHomeo (scheme (q.model φ W) φ W u) (q.rate/2) φ W := by
  intro i a m hi ha
  obtain ⟨r,C,d,ξ,v,hr,hs,hd,hj⟩ := h i a m hi ha
  refine ⟨r,C,d,hr,hs,hd,?_⟩
  filter_upwards [hj,q.band_parameters φ W v] with j hf hp
  obtain ⟨f,hn⟩ := hf
  refine ⟨f,?_⟩
  filter_upwards [hn] with n hh
  let z := q.testPoint (i n) (a n) j
  obtain ⟨l,hl⟩ := hh
  exact ⟨z,v.D,ξ,v.a,q.band φ W v j z l (hp z),q.testPoint_law φ W u (i n) (a n) j,
    hl (hp z)⟩

theorem Measurements.recorded (h : q.Measurements φ W u) :
    RecordedMeasurements lawHomeo (scheme (q.model φ W) φ W u) (q.rate/2) φ W := by
  obtain ⟨s,r,b,v,hc,hh⟩ := h
  refine ⟨s,r,b,hc,?_⟩
  intro i a m hi ha
  filter_upwards [hh i a m hi ha,q.band_parameters φ W v] with j hn hp
  filter_upwards [hn] with n hz
  let z := q.testPoint (i n) (a n) j
  obtain ⟨l,hl⟩ := hz
  obtain ⟨y,hy⟩ := hl (hp z)
  exact ⟨v.D,v.a,q.band φ W v j z l (hp z),y,q.testPoint_law φ W u (i n) (a n) j,hy⟩

end Critical.Trajectory.Chart
