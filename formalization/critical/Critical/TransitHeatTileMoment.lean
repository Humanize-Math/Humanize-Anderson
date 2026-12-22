import Critical.TransitHeatTileBill
import Critical.TransitHeatOffsets
import Critical.TransitHeatVector

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTileMomentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

open scoped ENNReal
open Tangent Tangent.Match Trajectory
open Lifts (MatrixData)
namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j+1 < s.grid.k) (hy : y ∈ s.grid.arc (j+1))
    (hi : i < j) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans (Nat.lt_of_succ_lt hj))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


variable {H a D : ℝ} {U : ℕ → (ℕ → Ω) → UnitTorusOperator}
    {X : Tangent.Match.Velocity MatrixData}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def gridPrice (m : Method q.setup) (v : Input) (A D Q η P : ℝ) (j d : ℕ) :=
  let Z := ((j+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A))
  4 * wholePrice v A D ((Q^3)^14*Z) Z η P d

theorem tile_envelope {Q : ℝ} (ha : s.Account Q) (hA : 8*(2+1+B+1)+2 ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hx : X.1 = 1)
    (hv : ‖direction (reverseVelocity a w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    {off : ℕ → Prop} (hu : WindowResponse h U off)
    {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] (hμ : μ ≤ (ν₀).restrict (h.safe (j+1)))
    {I : Type} [Fintype I] (pick : I → ℕ) {d : ℕ} (hp : ∀ i, pick i < j)
    (ht : ∀ i, t₀ ≤ A^d*s.grid.t (pick i+1)) (hd : 0 ≤ D)
    (hm : ∀ i, (s.full_trial (lt_of_le_of_lt (hp i) (Nat.lt_of_succ_lt hj))).blockNorm
      h a X (U (pick i)) ≤ ENNReal.ofReal D)
    (hs : ∀ i, ∀ l ∈ Finset.Ico (pick i) (j+1), off (l+1))
    (x : UnitTorus × UnitTorus) {η F : ℝ}
    (hc : ∀ᵐ z ∂μ, ∃ i, ∀ (v : Input) (V : ℕ → UnitTorusOperator) (Y : ℝ),
        h.Follows z v V (pick i) (j+1) → (∀ l ∈ Finset.Icc (pick i) (j+1), ‖V l‖ ≤ Y) →
        Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V (j+1))) x ≤
          F*h.tileCost hj (hp i) z v V x η Y) :
    let v := direction (reverseVelocity a w.2.1.2.1 X)
    let T z := sandwich (c₀) z v.2.1 (Shot.combined h v U z (j+1))
    ∃ G : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ G z) ∧
      Cost μ G ((Fintype.card I:ℝ)*(F*gridPrice m v A D Q η (μ.real univ) (j+1) d)) ∧
      ∀ᵐ z ∂μ, Shot.power (c₀) (T z) x ≤ G z := by
  intro v T
  have hj' := Nat.lt_of_succ_lt hj
  obtain ⟨Z,hZ,hz,hy'⟩ := h.window_cap ha hA hw hv hj.le (fun l hl => hu.size l (hl.trans hj.le))
  have hn := hZ.restrict (fun _ => sq_nonneg _) hμ
  let R := ((j+1+1:ℕ):ℝ)*(2*(1+faceReserve m (crudePrice m) A+faceReserve m (crudePrice m) A))
  have hm₀ : 0 ≤ R := by unfold R faceReserve; positivity
  have hq := ha.pos
  have hm₁ : 0 ≤ (Q^3)^14*R := by positivity
  let f (i : I) (z : ℕ → Ω) := h.tileCost hj (hp i) z v (Shot.combined h v U z) x η (Z z)
  have hc' (i : I) : ∃ G : (ℕ → Ω) → ℝ, (∀ z, f i z^2 ≤ G z) ∧
      Cost μ G (gridPrice m v A D Q η (μ.real univ) (j+1) d) := by
    have hμ' := hμ.trans (Measure.restrict_mono (h.heat_safe (Nat.le_succ j)) le_rfl)
    have hm' := hu.measured (pick i) (lt_of_le_of_lt (hp i) hj') a X hx
    have hh := h.measured_face hj' (hp i) hw hx (U := U) hμ' hm'
    have hb := window_norm hh hn (fun z => hy' z _ ((hp i).trans (Nat.lt_succ_self j)))
    exact h.tile_bill hj' (hp i) hj hw hx hμ' hm' hd (hm i) x (ht i) hm₁ hm₀ hn
      (fun z => (norm_nonneg _).trans (hz z 0 (Nat.zero_le _))) hb η
  have he := ae_all_iff.mpr (fun i => ae_mono hμ (Shot.Propagates.along h (hu.carry hj.le (hs i) v)))
  have hb : ∀ᵐ z ∂μ, ∃ i, Backheat.reading (c₀) (T z) x ≤ F*f i z := by
    filter_upwards [hc,he] with z hzc hze
    obtain ⟨i,hi⟩ := hzc
    exact ⟨i,hi _ _ (Z z) (hze i) (fun l hl => hz z l (Finset.mem_Icc.mp hl).2)⟩
  obtain ⟨G,hn',hG,hg⟩ := choices hc' (fun z => reading_nonneg (c₀) (T z) x) hb
  refine ⟨G,hn',hG,?_⟩
  simpa only [reading_sq] using hg

end Room

end Gauge
end Critical.Shield.Method.Vary
