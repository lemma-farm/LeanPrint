import tests.profiles.Registry

open ProfileTests

@[profile_test] def profileA : Label := fun _ => "A"

namespace ScopedProfileA
@[scoped profile_test 3000] def profileScopedA : Label := fun _ => "scoped A"
end ScopedProfileA

section
@[local profile_test 5000] def savedLocalA : Label := fun _ => "A local saved"
run_cmd do
  Lean.modifyEnv fun env => saved.addEntry env (label.snapshot env)
end
#assert_profile "A"
