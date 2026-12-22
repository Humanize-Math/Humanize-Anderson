import Critical.AnnulusFrozenTicket

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTicketsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

variable {c C ε D κ b₀ : ℝ} {v : Input} {U : (ℕ → Ω) → Op} {k : ℕ}
local notation "E₀" => Real.exp (c*A)*H
local notation "entryOrder" => Board.order (window) (raise)

/-- Only restricted, physical, trial bounds enter the earlier-point
estimate. No separate unweighted bound on the matrix drift is used. -/
def FrozenTickets (h : s.Room w) {l : ℕ} (hl : l < s.grid.k) (f n a : ℕ)
    (u c H σ : ℝ) (μ : Measure (ℕ → Ω)) (E : Set (ℕ → Ω))
    (v : Input) (U : (ℕ → Ω) → Op) :=
  ∀ i, ∀ hi : i < l, A^f*s.grid.t (i+1) ≤ (s.grid.t (l+1)) → (s.grid.t (l+1)) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    ∃ V : (ℕ → Ω) → ℕ → Op,
      (∀ᵐ z ∂μ, h.FrozenFollows z v (V z) i l) ∧
      FrozenCoarse (P:=P) i l μ V σ (Real.exp (c*A)*H) ∧
      h.frozenStamped (hi.trans hl) l a (Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H σ μ E v V ∧
      frozenHistory s l a (Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))) u H μ E (h.frozenCurrent l σ U V)

theorem frozen_choices_bound [IsFiniteMeasure μ]
    (ha : s.Account (Real.exp (2*A))) (hm : ((s.grid.k:ℝ)+1)*2 ≤ Real.exp (2*A))
    (hμ : μ ≤ ν₀) (hs : 0 < σ) (hh : 0 ≤ H) (hv : σ*‖kinetic v.2.1‖ ≤ (E₀))
    (hl : l < s.grid.k) (hk : l ≤ k) (hf : 1 ≤ f)
    (ht : A^(window)*s.grid.t 0 ≤ t₀) (he : 0 ≤ ε) (hb : 0 ≤ b₀)
    (hp : FrozenWindow s (window) n b₀ K η C ε D κ o)
    (hE : MeasurableSet E)
    (hc : ∀ᵐ z ∂μ, z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (window) A)
    (hd : h.FrozenDiscount l a (entryOrder) u)
    (hdata : h.FrozenTickets hl f n a u c H σ μ E v U) :
    Guard μ (touching)
      (fun z x => σ*‖h.frozenVectorRate l z v (U z) x‖)
      (((2*n+1 : ℕ):ℝ)*Board.loss (window) (raise) (entryOrder) A c η H) := by
  obtain ⟨pick,hi,hbnd,hch⟩ := h.frozen_options hl hk hf ht he hb hp
  choose V hV hF hT hG using fun r => hdata (pick r) (hi r) (hbnd r).1 (hbnd r).2
  choose Z hZ hg using fun r => frozen_ticket ha hm hμ hs hh hv hl (hi r)
    (hF r) (raise) η hE hd (hT r) (hG r) (hbnd r).2
  obtain ⟨Y,hY,hy,hb',hc',hm'⟩ := Guard.choose hg
  rw [Fintype.card_fin] at hc'
  refine ⟨Y,hY,hy,hb',hc',?_⟩
  filter_upwards [hc,ae_all_iff.mpr hV,ae_all_iff.mpr hZ,hm'] with z hz hz' hz'' hzx
  intro x hx
  obtain ⟨r,hr⟩ := hch z (hz hx.2) x
  have hu := hr v (U z) (V r z) hs.le (hz' r) (hz'' r)
  rw [mul_assoc (A^(raise)),←mul_add (A^(raise))] at hu
  exact hu.trans (hzx x hx r)

end Room
end Gauge
end Critical.Shield.Method.Vary
