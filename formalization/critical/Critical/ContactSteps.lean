import Critical.ContactNoise
import Critical.ContactRecord

/-! All scalar cells on the original sequence of white noises. The
stopping point may be an arbitrary mesh index. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

def reached (k : ℕ) :=
  m.restored W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 k

theorem reached_join (k : ℕ) (u : ℕ → Ω) :
    ((m.reached W φ q p r h k).sample (fun _ => true)).A u =
      (m.reached W φ q p r h (k+1)).start.A u := rfl

theorem reached_sites (f : UnitTorusL2) (T : UnitTorusOperator)
    (basis : m.ReadyBasis φ (L+1) B)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hq : Principal p.kinetic) (hf : Trajectory.RealProbe f)
    (hT : HeatProfile T) (k : ℕ) (hk : k < r.k) {x : ℝ}
    (hx : |x| ≤ 2*β/1000) (ha : m.prefixAlarm W φ q p r x h.good.2.1.1 k) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∃ b : Cell (maskedScore (Seed.product P)
      (m.reached W φ q p r h k) T p.g f) p₀ f p.g K β N, b.P = T := by
  rw [reached,m.restored_mean W φ p.i r B p.c p.kinetic (Readout.reference p)
    h.good.2.1.1 k f hT p.g_positive]
  exact m.contact_record W φ q p r f T h basis a hq q.setup.short hf hT k hk hx ha

end Critical.Shield.Method
