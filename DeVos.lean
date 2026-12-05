import Std

namespace UnsolvedMath.DeVos

abbrev Vertex := Fin 9

/-- Vertices 0–2 form A, 3–6 form B, and 7–8 form C. -/
def edge (u v : Vertex) : Bool :=
  if u.val < 3 then
    v.val == (u.val + 1) % 3 || 7 ≤ v.val
  else if u.val < 7 then
    v.val < 3
  else
    3 ≤ v.val && v.val < 6

abbrev Layers := Bool → Vertex → Vertex → Bool

/-- The two labels are carried by exactly the same edges. -/
def layers : Layers := fun _ => edge

def outdegree (g : Layers) (label : Bool) (u : Vertex) : Nat :=
  (List.finRange 9).countP (g label u)

/-- In a two-label order every increasing path has length zero, one, or two.
The boolean `first` specifies which label comes first. -/
def Reaches (g : Layers) (first : Bool) (u v : Vertex) : Prop :=
  u = v ∨ g first u v = true ∨ g (!first) u v = true ∨
    ∃ w : Vertex, g first u w = true ∧ g (!first) w v = true

instance (g : Layers) (first : Bool) (u v : Vertex) :
    Decidable (Reaches g first u v) := by
  let p := fun w : Vertex => g first u w = true ∧ g (!first) w v = true
  have : Decidable (∃ w, p w) :=
    decidable_of_iff (¬ ∀ w, ¬ p w) Classical.not_forall_not
  unfold Reaches
  infer_instance

def reachCount (g : Layers) (first : Bool) (u : Vertex) : Nat :=
  (List.finRange 9).countP (fun v => decide (Reaches g first u v))

def reachTotal (g : Layers) (first : Bool) : Nat :=
  ((List.finRange 9).map (reachCount g first)).sum

/-- A rainbow cycle with two labels would be a loop or a two-edge cycle. -/
def NoRainbowCycle (g : Layers) : Prop :=
  (∀ label u, g label u u = false) ∧
    (∀ label u v, g label u v = true → g (!label) v u = false)

instance (g : Layers) : Decidable (NoRainbowCycle g) := by
  unfold NoRainbowCycle
  infer_instance

theorem noRainbowCycle : NoRainbowCycle layers := by decide

theorem degree_three : ∀ label u, outdegree layers label u = 3 := by decide

theorem reachCounts :
    ∀ first u, reachCount layers first u =
      (if u.val < 3 then 8 else if u.val < 7 then 6 else 7) := by decide

theorem reachTotals : ∀ first, reachTotal layers first = 62 := by decide

/-- The fixed-start order average is 6, and the vertex average for either order
is 62/9. The two strict inequalities are written with cleared denominators. -/
theorem counterexample :
    ∃ g : Layers, NoRainbowCycle g ∧
      (∀ label u, outdegree g label u = 3) ∧
      (∃ start : Vertex, reachCount g false start + reachCount g true start < 2 * (1 + 3 + 3)) ∧
      (∀ first, reachTotal g first < 9 * (1 + 3 + 3)) := by
  refine ⟨layers, noRainbowCycle, degree_three, ⟨3, by decide⟩, ?_⟩
  intro first
  rw [reachTotals]
  decide

end UnsolvedMath.DeVos
