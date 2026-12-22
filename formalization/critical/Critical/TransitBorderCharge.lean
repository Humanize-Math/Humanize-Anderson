import Critical.TransitBorderLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderChargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


def Charge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (n : ℝ) (j : ℕ) :=
  Checks P (a.r.pos (j+1)) (sheet W a n j).m
    (Seed.deviation a.i a.x a.τ (a.r.t (j+1)))

theorem of_trusted (h : a.trusted (supply P) j) :
    Charge W a ⌊a.i.length⌋₊ j := by
  let tile := a.r.tiles j
  intro u
  refine (measureReal_mono ?_).trans (h.safe u)
  rintro ω ⟨z,hz,hz'⟩
  apply m.activated W a.r a.a j (a.pre j) ω (tile.center u) z _ hz'
  rw [← hz]
  exact tile.near z

variable {b : Course (Space Ω) m} {n : ℝ}

private theorem of_eq {A H : RealAxis.HeatSymbol} {t t' c d : ℝ}
    {hp : 0 < t} {hp' : 0 < t'} {u v : Sample (Space Ω)}
    (ht : t = t') (ha : A = H) (hu : u = v) (hc : c = d)
    (h : Checks P hp' (Sync.decision W m H j hp' n v) d) :
    Checks P hp (Sync.decision W m A j hp n u) c := by
  subst t' H v d
  exact h

theorem transfer (he : Sync a b) (hx : a.x = b.x)
    (ht : ∀ l ≤ j+1, a.r.t l = b.r.t l) (h : Charge W b n j) :
    Charge W a n j := by
  have hc : Seed.deviation a.i a.x a.τ (a.r.t (j+1)) =
      Seed.deviation b.i b.x b.τ (b.r.t (j+1)) := by
    rw [he.input,hx,ht _ le_rfl,he.start]
  exact of_eq (m := m) (W := W) (j := j) (n := n) (ht _ le_rfl) he.symbol
    (he.phase _ (fun l hl => ht l (hl.trans (Nat.le_succ j)))) hc h

theorem interior (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    (hw : v.Works J R) (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊) (ht : t < -β*M)
    (hf : Face (g.rolling M x) t i)
    (hc : StrictPrefix (g.rolling M x) P i t (6*R)) :
    ∀ j < i, Charge W (g.rolling M x) ⌊A⌋₊ j := by
  obtain ⟨hf',hu⟩ := rolling_face g v x hl he ht hf
  have hh := g.rolling_sync v x hl he
  have hp := hc.transfer hh hf hf' hu
  obtain ⟨R',hR⟩ := hw.inward x hx
  have hs : StrictPrefix (v.sample x) P i t R' :=
    fun k hk t' ht' hu' => (hp k hk t' ht' hu').trans_le
      (mul_le_mul_of_nonneg_right hR.gap (v.sample x).i.variance_pos.le)
  have he' : (g.rolling M x).x = (v.sample x).x := by
    rw [← g.fixed_rolling hl]
    rfl
  intro j hj
  have h₀ := of_trusted (W := W) ((hR.reliable.2 i hf'.bound (hs.near hf').1) _ hj)
  rw [v.at_length,he] at h₀
  exact transfer hh he' (fun l h => hu _ (h.trans hj)) h₀

end Border
end Critical.Shield.Method.Vary
